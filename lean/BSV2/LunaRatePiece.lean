import BSV2.RAMEmitFee
import BSV2.RAMFrontLoop
import BSV2.LunaRateLayerCost



/-! A common allowance for the physical operations in a sparse layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM Filter Finset
variable {p d b : ℕ} [Fact p.Prime]
local instance piecePowerFact : Fact (1 < p^(d+1)) := ⟨Job.two p d⟩
noncomputable section

def pieceFee (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ :=
  100 * (ell z.val.n+1)^7 * ⌈layerUnit F z j⌉₊

structure PieceBound (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ) : Prop where
  extent_le : extent z ≤ pieceFee F z j
  mask_le : z.val.cold 4 + extent z ≤ pieceFee F z j
  entry_le : ∀ rev : Bool, (z.val.cold 4 + z.val.layerSize) +
    (points z + rowFee F z rev j) ≤ pieceFee F z j
  projection_le : ∀ v : Request, bothFee F 4 z v (betaJ z j) ≤ pieceFee F z j
  normal_le : ∀ (rev : Bool) (i : ℕ), i < (sectionProgram z).length →
    extent z + allowanceAt F z rev j i ≤ pieceFee F z j
  return_le : z.val.layerSize ≤ pieceFee F z j

theorem pieceFee_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    (pieceFee F z j : ℝ) ≤ 200*((ell z.val.n:ℝ)+1)^7*layerUnit F z j := by
  have hu := layerUnit_one F z j he ha
  have hc := Nat.ceil_lt_add_one (show 0 ≤ layerUnit F z j by linarith only [hu])
  unfold pieceFee
  push_cast
  calc
    _ ≤ (100*((ell z.val.n:ℝ)+1)^7)*(2*layerUnit F z j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc,hu]) (by positivity)
    _ = _ := by ring

end
end BSV2.RAM.Main.Job.WideJob

