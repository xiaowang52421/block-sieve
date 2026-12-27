import BSV2.GridRunTourState
import BSV2.LunaSectionGridSelectOutliers

/-! The signed projections, summed over their physical scales, act on precisely the exceptional addresses. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)

theorem both_value (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z)
    (hb : 0 < β) (hr : 2^SparseCount.root (axes z) (ell z.val.n) β ≤ axes z) :
    bothValue z v β adj D = portion z v adj (Coding.strip (rankAt z) (outliers z v β)) D := by
  rw [outliers_eq_abnormal]
  exact sum_portions_abnormal z v adj (outlierLayer z v) rfl rfl β hb hr D

end WideJob
end

end BSV2.RAM.GridRun.Job
