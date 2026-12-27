import BSV2.GridRunStage
import BSV2.LunaSelectGridApply
import BSV2.LunaSelectGridSection
import BSV2.LunaSpaceGridExitRequest

/-! Write the exceptional-address projection of one resident plate to another. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact (1 < p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {rev : Bool} {j ref : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)} {a k : ℕ}

theorem Stage.maskBad (L : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hr : Frozen Γ ref) (ht : ∀ y, ref y < clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate true
        (abnormal (sectionStep (u y) (2*ref y+1)
          (by rw [sectionProgram_length]; have := ht y; omega)).plan (betaJ (u y) (j y))) (D y)))
      (fun y => (u y).val.cold 4 + extent (u y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  let E := (L.scope t).edge ha hk ne (fun y => hd (f y)) H
  have e : Express Δ (fun y => projectRequest (u (f y)) (tempAt (u (f y))) 0 0 (ref (f y)) false) :=
    project_request false E.live E.temp (.const 0) (.const 0) (hr.scope t)
  have h := apply_outliers true 4 E.live e (L.layer.beta.scope t) E.read E.write E.temp
    (fun y => betaJ_le _ _) (fun y => ht (f y)) E.sep E.lo E.hi E.input
  exact h.post fun y w hw => by
    rw [project_outliers _ _ _ _ _ _ _ (ht (f y))] at hw
    exact hw

end
end BSV2.RAM.GridRun.Job.WideJob
