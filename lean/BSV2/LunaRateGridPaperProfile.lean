import BSV2.SparseCountRates

/-! The paper uses the address count N and the extension rank e separately.
This identity keeps both factors, including at rank zero. -/
namespace BSV2.SparseCount

theorem target_eq_paper (e r N H : ℕ) (α : ℝ) (h : ℕ) :
    target e r N H α h =
      (N:ℝ)*(e:ℝ)*(r:ℝ) *
        min ((H:ℝ)^α) (((H:ℝ)/(1+(h:ℝ)))^(2*α)) := by
  unfold target Cost.profile
  ring

theorem target_zero_rank (r N H : ℕ) (α : ℝ) (h : ℕ) :
    target 0 r N H α h = 0 := by
  simp [target]

theorem profile_zero_deficit {H : ℕ} {α : ℝ} (hH : 1 ≤ H) (ha : 0 ≤ α) :
    Cost.profile H α 0 = (H:ℝ)^α := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp := Real.rpow_le_rpow_of_exponent_le hh (show α ≤ 2*α by linarith)
  simpa only [Cost.profile, Nat.cast_zero, add_zero, div_one] using min_eq_left hp

end BSV2.SparseCount

