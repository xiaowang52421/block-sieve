import BSV2.GridRunPaper
import BSV2.ShearConvert

/-! The sparse tensor theorem with only the ordinary width-to-listing shear hypothesis. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

variable {p d : ℕ} [Fact p.Prime] [Fact (1 < p^(d+1))] [NeZero (p^(d+1))]

theorem sparse_bound_of_listing {α K : ℝ} (k : ℕ) (hK : 0 ≤ K)
    (hl : 1/2 ≤ α) (hu : α ≤ 1) (U : Bank.GeneratedShear (p^(d+1)) α) :
    SparseBound p d α K k := by
  obtain ⟨V⟩ := U.source hu
  exact sparse_bound_of_shear k hK hl hu V

end

end BSV2.RAM.GridRun
