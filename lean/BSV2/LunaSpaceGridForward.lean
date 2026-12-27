import BSV2.LunaEdgesGridBranch
import BSV2.LunaSpaceGridUpdate

/-! The surviving normal plate and the accumulated first exceptions advance together. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM.Gen
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j i : X → ℕ}

theorem Meter.forwardStep (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) (D : ∀ y, Plate (u y)) :
    Transition Γ u false j (fun y => forwardBank (u y) (j y) (D y) (i y))
      (fun y => forwardBank (u y) (j y) (D y) (i y+1)) (fun y => pieceFee F (u y) (j y)) := by
  let V y := forwardPair (u y) (j y) (D y) (i y)
  have step := M.forwardBad (C:=fun y => forwardBank (u y) (j y) (D y) (i y))
    (D:=fun y => (V y).2) hi he (fun _ => rfl)
  have upd := M.updateForward hi he D (fun y => (V y).1) (fun y => (V y).2)
    (fun y => badAt (u y) false (j y) (i y) (he y) (V y).2)
  exact (step.chain upd).congr fun y => (forwardBank_step (u y) (j y) (i y) (he y) (D y)).symm

theorem Meter.forwardLoop (M : Meter Γ u F c j) (D : ∀ y, Plate (u y)) :
    Transition Γ u false j (fun y => forwardBank (u y) (j y) (D y) 0)
      (fun y => forwardBank (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => 2*clockAt (u y)*(pieceFee F (u y) (j y)+1)) := by
  refine Transition.cycle (I:=fun y => forwardBank (u y) (j y) (D y))
    (R:=fun y => pieceFee F (u y) (j y)) M.layer.live ?_
  intro Y Δ f t h hh he
  exact (M.scope t).forwardStep hh he (fun y => D (f y))

end
end BSV2.RAM.GridRun.Job.WideJob
