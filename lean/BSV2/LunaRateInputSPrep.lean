import BSV2.LunaRateInputS
import BSV2.RAMBootstrap

namespace BSV2.Cost

open BSV2.RAM

noncomputable section

theorem width_input_le {n S : ℕ} {α : ℝ} (hs : Resolution n S) :
    (width n S : ℝ) ≤ 9 * inputAmount n S α := by
  have h₁ := width_real_le hs
  have h₂ : 0 ≤ (n.sqrt : ℝ) := by positivity
  have h₃ : 0 ≤ (S : ℝ) * (H n : ℝ) ^ (α - 1/2) := by positivity
  rw [mul_div_assoc] at h₁
  unfold inputAmount
  linarith

/-- The concrete setup budget is charged to the same input-sensitive term. -/
theorem preparation_input_bound {n S : ℕ} {α : ℝ} (hs : Resolution n S) :
    (Preparation.totalCost n S : ℝ) ≤ 165600 * (ell n : ℝ) * inputAmount n S α := by
  calc
    (Preparation.totalCost n S : ℝ) ≤ (Preparation.budget n S : ℝ) := by
      exact_mod_cast Preparation.budget_ok hs
    _ = 18400 * (width n S : ℝ) * (ell n : ℝ) := by
      simp only [Preparation.budget, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ 18400 * (9 * inputAmount n S α) * (ell n : ℝ) := by
      gcongr
      exact width_input_le hs
    _ = _ := by ring

end

end BSV2.Cost

