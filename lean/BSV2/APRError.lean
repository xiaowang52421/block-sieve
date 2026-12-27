import BSV2.APRModulus

/-! Explicit loss budget at X = 2^(2*(K*g)^2). The factor W from
summing over characters is paid for before any divisor is chosen. -/
namespace BSV2.Primes
open Real Chebyshev Filter
noncomputable section

variable {d r W X g K b h : ℕ} {a C : ℝ}

theorem pick_K (ha : 0 < a) (C : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ 1 + |log (16*C)| ≤ a*K := by
  obtain ⟨K,hK⟩ := exists_nat_ge ((1+|log (16*C)|)/a)
  refine ⟨K+1,Nat.succ_pos _,?_⟩
  rw [mul_comm a]
  exact (div_le_iff₀ ha).mp (hK.trans (Nat.cast_le.mpr (Nat.le_succ _)))

theorem log_x (hX : X = 2^h) : log X ≤ (h:ℝ) := by
  rw [hX,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  simpa using mul_le_mul_of_nonneg_left ln_two_upper (Nat.cast_nonneg (α:=ℝ) h)

theorem log_lower (hX : X = 2^(2*b^2)) : (b:ℝ) ≤ √(log X) := by
  apply le_sqrt_of_sq_le
  rw [hX,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left ln_two_lower (sq_nonneg (b:ℝ))]

theorem modulus_range (hX : X = 2^(2*(K*g)^2)) (hw : W ≤ 2^g) (hk : 1 ≤ K) :
    (W:ℝ) ≤ exp (√(log X)) := by
  calc
    (W:ℝ) ≤ (↑(2^g:ℕ):ℝ) := Nat.cast_le.mpr hw
    _ ≤ exp (g:ℝ) := (log_le_iff_le_exp (by positivity)).mp (log_x rfl)
    _ ≤ _ := exp_le_exp.mpr ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hk)).trans
      (log_lower hX))

theorem multiplied_error (hX : X = 2^(2*(K*g)^2)) (hg : 1 ≤ g)
    (hw : W ≤ 2^g) (ha : 0 < a) (hc : 0 < C) (hK : 1 + |log (16*C)| ≤ a*K) :
    (W:ℝ) * (C * (X * exp (-(a * √(log X))))) ≤ (X:ℝ)/16 := by
  have h1 : (W:ℝ) ≤ exp (g:ℝ) := (Nat.cast_le.mpr hw).trans
    ((log_le_iff_le_exp (by positivity)).mp (log_x rfl))
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) g)
  have h3 := mul_le_mul_of_nonneg_left (log_lower hX) ha.le
  rw [Nat.cast_mul] at h3
  have h4 : 1 ≤ (g:ℝ) := Nat.one_le_cast.mpr hg
  have h5 : (g:ℝ) + log (16*C) ≤ a * √(log X) := by
    nlinarith [le_abs_self (log (16*C)),abs_nonneg (log (16*C))]
  have h6 : (W:ℝ)*(16*C) ≤ exp (a * √(log X)) := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 16*C)).trans ?_
    simpa only [exp_add,exp_log (by positivity : 0 < 16*C)] using exp_le_exp.mpr h5
  rw [exp_neg]
  calc
    _ = (W*(16*C):ℝ) * (exp (a * √(log X)))⁻¹ * (X/16:ℝ) := by ring
    _ ≤ 1 * (X/16:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact h6
    _ = _ := one_mul _

theorem chebyshev_losses (hX : X = 2^(2*b)) (hlarge : 7 ≤ X)
    (hw : 128*W*(2*b) ≤ 2^b) (hd : 0 < d) (hr : 0 < r) (he : d*r = W) :
    θ W + ((d:ℝ)+r+1) * (ψ X - θ X) ≤ (X:ℝ)/16 := by
  have hY : √(X:ℝ) = (2:ℝ)^b := by
    rw [hX,Nat.cast_pow,Nat.cast_ofNat,mul_comm,pow_mul,Real.sqrt_sq (by positivity)]
  have hy : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hh : 1 ≤ (↑(2*b:ℕ):ℝ) := Nat.one_le_cast.mpr (by
    by_contra! h
    rw [show 2*b = 0 by omega,pow_zero] at hX
    omega)
  have h1 := psi_sub_theta_le (x:=X) (Nat.one_le_cast.mpr (by omega))
  rw [hY] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (log_x hX) (by positivity))
  have h3 := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) W)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [ln_two_upper]
  have h5 : (d:ℝ)+r+1 ≤ 3*(W:ℝ) := by
    have hl : d ≤ W := he ▸ Nat.le_mul_of_pos_right _ hr
    have hq : r ≤ W := he ▸ Nat.le_mul_of_pos_left _ hd
    exact_mod_cast (show d+r+1 ≤ 3*W by omega)
  have h6 : 128*(W:ℝ)*(↑(2*b:ℕ):ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hw
  have h7 := one_le_mul_of_one_le_of_one_le hy hh
  have h8 : (X:ℝ) = (2:ℝ)^b * (2:ℝ)^b := by
    rw [hX,Nat.cast_pow,Nat.cast_ofNat,two_mul,pow_add]
  have h9 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α:=ℝ) W)
  have h10 := h3.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))
  have h11 := mul_le_mul h5 h2 (sub_nonneg.mpr (theta_le_psi X)) (by positivity)
  have h12 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (2:ℝ)^b)
  linarith only [h8,h9,h10,h11,h12]

theorem pair_rich (hX : X = 2^(2*b)) (hlarge : 7 ≤ X)
    (hw : 128*W*(2*b) ≤ 2^b) (hs : Squarefree W)
    {B : ℝ} (hb : 0 ≤ B) (hee : (W:ℝ)*B ≤ (X:ℝ)/16)
    (est : ∀ χ : Char W, χ ≠ 1 → twisted X χ ≤ B) : PairRich W X := by
  rintro d r rfl
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul hs.ne_zero)
  have hr := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  have h1 := pair_weight (Nat.coprime_of_squarefree_mul hs) hb est
  have h2 := chebyshev_losses hX hlarge hw hd hr rfl
  have h3 := (mul_le_mul_of_nonneg_left ln_two_lower
    (Nat.cast_nonneg (α:=ℝ) X)).trans (psi_ge_of_seven_le hlarge)
  linarith only [h1,h2,h3,hee,Nat.cast_nonneg (α:=ℝ) X]

end
end BSV2.Primes
