import BSV2.APRSharp

namespace BSV2.Primes
open Real Chebyshev Filter

theorem imprimitive_room {W X b : ℕ} (hX : X = 2^(2*b)) (hx : 7 ≤ X)
    (hw : 128*W*(2*b) ≤ 2^b) :
    (W:ℝ)*(2*(θ W + (ψ X - θ X))) ≤ (X:ℝ)/16 := by
  have hb : 0 < 2*b := by
    by_contra! h
    rw [show 2*b = 0 by omega, pow_zero] at hX
    omega
  have hw' : W ≤ 2^b :=
    (Nat.le_mul_of_pos_right (128*W) hb).trans hw |>.trans' (by omega)
  have hy : √(X:ℝ) = (2:ℝ)^b := by
    rw [hX, Nat.cast_pow, Nat.cast_ofNat, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  have hψ := psi_sub_theta_le (x:=X) (Nat.one_le_cast.mpr (by omega))
  rw [hy] at hψ
  have hψ' := hψ.trans (mul_le_mul_of_nonneg_left (log_x hX) (by positivity))
  have hθ := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) W)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [ln_two_upper]
  have hθ' := hθ.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))
  have hY : (W:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hw'
  have hb' : (1:ℝ) ≤ (2*b:ℕ) := Nat.one_le_cast.mpr hb
  have hθ'' : θ W ≤ 2*((2:ℝ)^b)*((2*b:ℕ):ℝ) :=
    hθ'.trans ((mul_le_mul_of_nonneg_left hY (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hb'))
  have hsum : θ W + (ψ X - θ X) ≤ 4*((2:ℝ)^b)*((2*b:ℕ):ℝ) := by
    linarith only [hθ'',hψ']
  have hsum' := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2*W by positivity)
  have hwR : (128:ℝ)*W*(2*b:ℕ) ≤ (2:ℝ)^b := by exact_mod_cast hw
  have hwR' := mul_le_mul_of_nonneg_right hwR (show (0:ℝ) ≤ 2^b by positivity)
  have hXX : (X:ℝ) = (2:ℝ)^b * (2:ℝ)^b := by
    rw [hX, Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add]
  nlinarith only [hsum', hwR', hXX, Nat.cast_nonneg (α:=ℝ) X]

end BSV2.Primes

