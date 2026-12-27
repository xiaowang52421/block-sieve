import BSV2.LunaRateGridAllowance
import BSV2.LunaRateGridBoth
import BSV2.LunaRateGridBill

/-! The physical operations paid by the per-section allowance. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

structure PieceBound (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) : Prop where
  extent_le : extent z ≤ pieceFee F z j
  mask_le : z.val.cold 4 + extent z ≤ pieceFee F z j
  entry_le : ∀ rev : Bool, (z.val.cold 4+points z) + rowFee F z rev j ≤ lapFee F z j
  projection_le : ∀ v : Request, bothFee F 4 z v (betaJ z j) ≤ pieceFee F z j
  normal_le : ∀ (rev : Bool) (i : ℕ), i < (sectionProgram z).length →
    extent z + allowanceAt F z rev j i ≤ pieceFee F z j
  return_le : z.val.layerSize ≤ pieceFee F z j

end
end BSV2.RAM.GridRun.Job.WideJob
