import BSV2.LunaEdgesGridMaskBadRequest
import BSV2.LunaSectionGridSelectOutliers

/-! Identify the signed tails with the abnormal rows of the reference shear. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem outliers_eq_section (z : WideJob p d b) (v : Request) (β : ℕ)
    (hv : v.ref < clockAt z) :
    outliers z v β = SparseCount.abnormal
      (sectionStep z (2*v.ref+1) (by rw [sectionProgram_length]; omega)).plan β := by
  rw [outliers_eq_abnormal,sectionStep_odd_plan z v.ref hv]
  rfl

theorem outliers_same_ref (z : WideJob p d b) (v v' : Request) (β : ℕ)
    (hv : v.ref = v'.ref) : outliers z v β = outliers z v' β := by
  simp only [outliers,scores,hv]

end
end BSV2.RAM.GridRun.Job.WideJob
