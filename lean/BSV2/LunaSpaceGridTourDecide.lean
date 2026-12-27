import BSV2.GridRunTourFire
import BSV2.LunaSpaceGridTourInactive
import BSV2.RAMWorkGuard

/-! Test the generated marker before executing an accepted scale. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale (Groups)
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc src dst : X → ℕ}
variable {F : Kernel (p^(d+1))} {c h : ℕ}

namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}

theorem decide_step (adj : Bool) (hl : Frozen Γ l)
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => stepFee F h (u y) (q y) (s y) (l y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + stepValue (u y) (q y) (s y) adj (D y) (l y))) := by
  let A y := l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y)
  have ht : Test Γ A := marker_test (m:=fun y => axes (u y))
    (L:=fun y => ell (u y).val.n) (s:=s) (l:=l) hk
  refine Work.guard ht ?_ ?_
  · let v := (Γ.restrict (Subtype.val (p:=A))).live
    exact (T.scope v).fire (D:=fun y => D y.val) (A₀:=fun y => A₀ y.val) adj
      (hl.scope v) (hk.scope v) (fun y => y.property)
      (fun y => prior y.val) (fun y => input y.val) (fun y => old y.val)
  intro y no
  rw [step_none _ _ _ _ _ _ no,add_zero]
  exact ⟨Commit.refl _ _ _ _,old y⟩

end Tour
end
end BSV2.RAM.GridRun.Job.WideJob
