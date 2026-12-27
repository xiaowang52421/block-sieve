import BSV2.LunaRateReady

/-! Charge the dense alternative to the same common fee. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem ReadyBill.dense_le {F : Provider (p^(d+1))} {c j : ℕ} {z : WideJob p d b}
    (h : ReadyBill F c z) (hs : ¬ sparseJ z j) : fullCost F 4 z ≤ pieceFee F z j := by
  let U := ⌈layerUnit F z j⌉₊
  have hu : (fullCost F 4 z:ℝ) ≤ 8*(U:ℝ) :=
    (fullCost_layerUnit F z j h.high h.alpha hs).trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  have hn : fullCost F 4 z ≤ 8*U := by exact_mod_cast hu
  have hm : 8 ≤ 100*(ell z.val.n+1)^7 := by
    have hp : 0 < (ell z.val.n+1)^7 := by positivity
    omega
  exact hn.trans (Nat.mul_le_mul_right U hm)

end
end BSV2.RAM.Main.Job.WideJob
