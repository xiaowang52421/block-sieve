import BSV2.LunaEdgesGridBackCore
import BSV2.LunaEdgesGridReverse
import BSV2.LunaEdgesGridEven
import BSV2.LunaSpaceGridOdd

/-! Traverse the section backwards with parity-dependent transitions. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j i : X → ℕ}

theorem Meter.evenBad (M : Meter Γ u F c j) (rev : Bool)
    {C : ∀ y, Buffers (u y)} (he : ∀ y, i y < (sectionProgram (u y)).length)
    (ho : ∀ y, i y % 2 = 0) (D : ∀ y, Plate (u y)) :
    Transition Γ u rev j C (fun y => putAt (low (C y)) 3
      (badAt (u y) rev (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine (M.zero (C:=C) (rev:=rev) (by decide : 3<8)).keep_low ?_ ?_
  · exact fun _ _ hk => putAt_hi hk le_rfl _ _
  · intro y
    rw [badAt_even_mod (u y) rev (j y) (i y) (he y) (ho y) (D y)]
    rfl

theorem Meter.forwardBad (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) {C : ∀ y, Buffers (u y)}
    {D : ∀ y, Plate (u y)} (hd : ∀ y, C y 2 = some (D y)) :
    Transition Γ u false j C (fun y => putAt (low (C y)) 3
      (badAt (u y) false (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine Transition.parity hi ?_ ?_
  · intro Y Δ f t ho
    exact (M.scope t).evenBad false (fun y => he (f y)) ho (fun y => D (f y))
  · intro Y Δ f t ho
    exact (M.scope t).oddForward (hi.scope t) (fun y => he (f y)) ho (fun y => hd (f y))

theorem Meter.reverseBad (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) {C : ∀ y, Buffers (u y)}
    {D : ∀ y, Plate (u y)} (hd : ∀ y, C y 0 = some (D y)) :
    Transition Γ u true j C (fun y => putAt (low (C y)) 3
      (badAt (u y) true (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine Transition.parity hi ?_ ?_
  · intro Y Δ f t ho
    exact (M.scope t).evenBad true (fun y => he (f y)) ho (fun y => D (f y))
  · intro Y Δ f t ho
    exact (M.scope t).oddReverse (hi.scope t) (fun y => he (f y)) ho (fun y => hd (f y))

end
end BSV2.RAM.GridRun.Job.WideJob
