import BSV2.GridRunTourRun
import BSV2.GridRunTourValue
import BSV2.LunaSpaceGridTourSigns

/-! Execute both signs and recover the exceptional-address projection. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s loc src dst : X → ℕ}
variable {F : Kernel (p^(d+1))} {c h : ℕ}

namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}

theorem combine (adj : Bool)
    (sep : ∀ y, DisjointTour (u y) (src y) (dst y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => bothFee F h (u y) (q y) (s y)) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + bothValue (u y) (q y) (s y) adj (D y)) (Γ.mem y) w) := by
  refine ((T.sign false).run adj sep prior input old).seq
    (S:=fun y => tourFee F h (u y) {q y with neg:=true} (s y)) ?_
  intro Y Δ f t R
  let B y := A₀ (f y) + tourValue (u (f y)) {q (f y) with neg:=false} (s (f y)) adj (D (f y))
  refine (((T.sign true).scope t).run (D:=fun y => D (f y)) (A₀:=B) adj
    (fun y => sep (f y)) (fun y => (R y).state) (fun y => (R y).input)
    (fun y => (R y).acc)).post ?_
  intro y w hw
  rw [bothValue,← add_assoc]
  exact (R y).next hw

theorem project (adj : Bool)
    (hr : ∀ y, 2^SparseCount.root (axes (u y)) (ell (u y).val.n) (s y) ≤ axes (u y))
    (sep : ∀ y, DisjointTour (u y) (src y) (dst y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => bothFee F h (u y) (q y) (s y)) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + portion (u y) (q y) adj
          (Coding.strip (rankAt (u y)) (outliers (u y) (q y) (s y))) (D y)) (Γ.mem y) w) := by
  refine (T.combine adj sep prior input old).post ?_
  intro y w hw
  rw [both_value _ _ _ _ _ (T.space y).pos (hr y)] at hw
  exact hw

end Tour
end
end BSV2.RAM.GridRun.Job.WideJob
