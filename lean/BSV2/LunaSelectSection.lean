import BSV2.LunaSelectOutliers
import BSV2.LunaMovesSectionPlan

/-! The complete exceptional set is the odd section step's abnormal set. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem outliers_eq_section (z : WideJob p d b) (v : Request) (β : ℕ)
    (hv : v.ref < clockAt z) :
    outliers z v β = SparseCount.abnormal
      (sectionStep z (2*v.ref+1) (by rw [sectionProgram_length]; omega)).plan β := by
  rw [outliers_eq_abnormal, lunaSectionShear_plan z v.ref hv]
  rfl

theorem outliers_same_ref (z : WideJob p d b) (v v' : Request) (β : ℕ)
    (hv : v.ref = v'.ref) : outliers z v β = outliers z v' β := by
  simp only [outliers,scores,hv]

end
end BSV2.RAM.Main.Job.WideJob
