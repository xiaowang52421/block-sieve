import BSV2.Growth

/-! The logarithm of the word-length parameter is sublinear in that parameter. -/
namespace BSV2.Cost
open Real Filter Asymptotics

noncomputable section

theorem log_ell_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (ell n : ℝ) ≤ c*(ell n : ℝ) := by
  have h : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c*x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound hc,
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hx' : |Real.log x| ≤ c*x := by
      simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg hx0] using hx
    exact (le_abs_self _).trans hx'
  exact (tendsto_natCast_atTop_atTop.comp ell_to_top).eventually h

end
end BSV2.Cost
