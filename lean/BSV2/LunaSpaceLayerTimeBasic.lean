import BSV2.LunaRatePiece
import BSV2.LunaRateLayerCost

/-! Physical cost allowances for a complete layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

def lapFee (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ :=
  (2*clockAt z)*(pieceFee F z j+1)+pieceFee F z j

def layerBill (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ := by
  classical
  exact z.val.cold 4 + (if sparseJ z j then lapFee F z j else fullCost F 4 z)

end
end BSV2.RAM.Main.Job.WideJob

