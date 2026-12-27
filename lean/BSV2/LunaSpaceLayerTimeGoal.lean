import BSV2.LunaSpaceLayerTimeUnit

/-! The complete physical layer allowance fits the live cost goal. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

theorem layerBill_goal (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n)
    (ha : F.alpha z.val.n ≤ 1) :
    ((layerBill F z j+1 : ℕ):ℝ)*(H z.val.n:ℝ) ≤
      Cost.goal z.val.design (clockRatePower 15) (F.alpha z.val.n) j :=
  (mul_le_mul_of_nonneg_right (layerBill_layerUnit F z j he ha) (by positivity)).trans
    (layerUnit_goal F z j 15 he hb)

end
end BSV2.RAM.Main.Job.WideJob

