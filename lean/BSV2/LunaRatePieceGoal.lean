import BSV2.LunaRatePieceProof

/-! Absorb a fixed polynomial multiple of the common fee into the goal. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem pieceFee_goal (F : Provider (p^(d+1))) (z : WideJob p d b) (j t : ℕ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n)
    (ha : F.alpha z.val.n ≤ 1) :
    ((ell z.val.n:ℝ)+1)^t * (pieceFee F z j:ℝ) * (H z.val.n:ℝ) ≤
      200*Cost.goal z.val.design (clockRatePower (t+7)) (F.alpha z.val.n) j := by
  calc
    _ ≤ ((ell z.val.n:ℝ)+1)^t *
        (200*((ell z.val.n:ℝ)+1)^7*layerUnit F z j) * (H z.val.n:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pieceFee_layerUnit F z j he ha) (by positivity))
        (by positivity)
    _ = 200*(((ell z.val.n:ℝ)+1)^(t+7)*layerUnit F z j*(H z.val.n:ℝ)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (layerUnit_goal F z j (t+7) he hb) (by norm_num)

end
end BSV2.RAM.Main.Job.WideJob

