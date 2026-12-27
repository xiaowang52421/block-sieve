import BSV2.Accounts

namespace BSV2.Cost

open Filter Supply

noncomputable section

def inputAmount (n S : ℕ) (α : ℝ) : ℝ :=
  (n.sqrt : ℝ) + (S : ℝ) * (H n : ℝ) ^ (α - 1/2) + (n : ℝ) / (S : ℝ)

theorem width_real_le {n S : ℕ} (hs : Resolution n S) :
    (width n S : ℝ) ≤ 9 * (n : ℝ) / (S : ℝ) := by
  have hS : 0 < S := by have := hs.1; omega
  have hw := (width_bounds hS (hs.2.1.trans (Nat.sqrt_le_self n))).2
  have hw' : (width n S : ℝ) * (S : ℝ) ≤ 9 * (n : ℝ) := by
    exact_mod_cast hw
  exact (le_div_iff₀ (by exact_mod_cast hS)).2 hw'

theorem amount_input_le {n S : ℕ} {α : ℝ} (hs : Resolution n S) :
    amount n S α ≤ 9 * inputAmount n S α := by
  have hw := width_real_le hs
  have ha : 0 ≤ (n.sqrt : ℝ) := by positivity
  have hb : 0 ≤ (S : ℝ) * (H n : ℝ) ^ (α - 1/2) := by positivity
  unfold amount inputAmount
  rw [mul_div_assoc] at hw
  linarith

theorem variable_resolution_input (k K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p d L S (D : Design p d n L S) (α : ℝ) (T : Counts),
      (1 : ℝ)/2 ≤ α → Resolution n S → Smooth n L → Fits D α k K T →
      (T.total n : ℝ) ≤ 14400 * ((k : ℝ) + 1) * (ell n : ℝ) ^ (k+9) *
        inputAmount n S α := by
  filter_upwards [variable_resolution k K] with n hn
  intro p d L S D α T ha hs hl ht
  calc
    (T.total n : ℝ) ≤ (factor n k : ℝ) * amount n S α :=
      hn p d L S D α T ha hs hl ht
    _ ≤ (factor n k : ℝ) * (9 * inputAmount n S α) :=
      mul_le_mul_of_nonneg_left (amount_input_le hs) (by positivity)
    _ = 14400 * ((k : ℝ) + 1) * (ell n : ℝ) ^ (k+9) * inputAmount n S α := by
      rw [factor_eq]
      push_cast
      ring

end

end BSV2.Cost

