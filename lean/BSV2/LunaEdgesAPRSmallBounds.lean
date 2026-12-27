import BSV2.APRSharp

namespace BSV2.Primes
open Real Filter Cost
noncomputable section

private theorem bits_power_small (C j : ℕ) :
    ∀ᶠ t : ℕ in atTop, C * bits t ^ j ≤ t := by
  filter_upwards [bits_top.eventually (power_absorb_nat (2*C) j),
    eventually_ge_atTop 1] with t ht hp
  have hb : 2 ^ bits t ≤ 2*t := by
    rw [bits, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hh : 2*(C*bits t^j) ≤ 2*t := by
    simpa only [mul_assoc] using ht.trans hb
  omega

theorem small_height (K : ℕ) : ∀ᶠ t : ℕ in atTop,
    2*(K*(48*bits t^2))^2 ≤ height t := by
  filter_upwards [bits_power_small (48*K^2) 3] with t ht
  calc
    _ = (96*bits t)*(48*K^2*bits t^3) := by ring
    _ ≤ (96*bits t)*t := Nat.mul_le_mul_left _ ht
    _ = height t := by unfold height span; ring

theorem small_control {X Y g h K : ℕ} {a C : ℝ}
    (hX : X = 2^h) (hh : 2*(K*g)^2 ≤ h) (hg : 1 ≤ g) (hk : 1 ≤ K)
    (hY : 1 ≤ Y) (hy : Y^2 ≤ 2^g) (ha : 0 < a) (hc : 0 < C)
    (hK : 1 + |log (32*C)| ≤ a*K) :
    (Y:ℝ) ≤ exp (√(log X)) ∧
      (Y:ℝ)^2 * (C * (X * exp (-(a * √(log X))))) ≤ (X:ℝ)/32 := by
  have hroot : ((K*g:ℕ):ℝ) ≤ √(log X) := by
    apply le_sqrt_of_sq_le
    rw [hX, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have hcoeff : (2:ℝ)*(((K*g:ℕ):ℝ))^2 ≤ (h:ℝ) := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_left ln_two_lower (show 0 ≤ (h:ℝ) by positivity)]
  have hgs : (g:ℝ) ≤ √(log X) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hk)).trans hroot
  have h1 : (Y:ℝ)^2 ≤ exp (g:ℝ) := by
    have hy' : (Y:ℝ)^2 ≤ (↑(2^g:ℕ):ℝ) := by exact_mod_cast hy
    exact hy'.trans ((log_le_iff_le_exp (by positivity)).mp (log_x (X:=2^g) rfl))
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) g)
  have h3 := mul_le_mul_of_nonneg_left hroot ha.le
  rw [Nat.cast_mul] at h3
  have h4 : 1 ≤ (g:ℝ) := Nat.one_le_cast.mpr hg
  have h5 : (g:ℝ) + log (32*C) ≤ a * √(log X) := by
    nlinarith [le_abs_self (log (32*C)), abs_nonneg (log (32*C))]
  have h6 : (Y:ℝ)^2*(32*C) ≤ exp (a * √(log X)) := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 32*C)).trans ?_
    simpa only [exp_add, exp_log (by positivity : 0 < 32*C)] using exp_le_exp.mpr h5
  constructor
  · have hy' : (Y:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast (show Y ≤ Y^2 by nlinarith)
    exact hy'.trans (h1.trans (exp_le_exp.mpr hgs))
  · rw [exp_neg]
    calc
      _ = ((Y:ℝ)^2*(32*C)) * (exp (a * √(log X)))⁻¹ * ((X:ℝ)/32) := by ring
      _ ≤ 1 * ((X:ℝ)/32) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact h6
      _ = _ := one_mul _

end
end BSV2.Primes

