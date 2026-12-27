import BSV2.LunaSpaceGridExitSpace
import BSV2.LunaSpaceGridTourCombine

/-! Run the interval projection and identify its exceptional mask. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ}
variable {j loc src dst lo hi ref : X → ℕ} {D A₀ : ∀ y, Plate (u y)}

theorem ProjectionSpace.project (W : ProjectionSpace Γ u F c j loc)
    (rev adj : Bool) (E : EdgeSpace Γ u src dst loc D)
    (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) (safe : ∀ y, baseAt (u y) ≤ dst y)
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => bothFee F 4 (u y)
      (projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) (betaJ (u y) (j y))) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + portion (u y) (projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) adj
          (Coding.strip (rankAt (u y)) (SparseCount.abnormal
            (sectionStep (u y) (2*ref y+1) (by rw [sectionProgram_length]; have := ht y; omega)).plan
            (betaJ (u y) (j y)))) (D y)) (Γ.mem y) w) := by
  have T := W.tour rev E ha hb hr ht
  have h := T.project adj (fun y => (W.layer.sparse y).2.2) (fun y => ⟨safe y,E.sep y⟩)
    W.prior E.input old
  refine h.post ?_
  intro y w hw
  rw [project_outliers _ _ _ _ _ _ _ (ht y)] at hw
  exact hw

end
end BSV2.RAM.GridRun.Job.WideJob
