import BSV2.LunaSelectOutliers

/-! Both signed sums give the operator on the complete exception set. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]

theorem sum_portions_outliers (z : WideJob p d b) (v : Request) (adj : Bool)
    (β : ℕ) (hb : 0 < β) (hr : 2^(SparseCount.root (axes z) (ell z.val.n) β) ≤ axes z)
    (D : Plate z) :
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z {v with neg:=false} adj (targets z {v with neg:=false} β i) D) +
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z {v with neg:=true} adj (targets z {v with neg:=true} β i) D) =
      portion z v adj (Coding.strip (rankAt z) (outliers z v β)) D := by
  rw [outliers_eq_abnormal]
  exact sum_portions_abnormal z v adj (outlierLayer z v) rfl rfl β hb hr D

end WideJob
end
end BSV2.RAM.Main.Job
