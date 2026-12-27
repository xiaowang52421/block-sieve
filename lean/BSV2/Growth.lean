import BSV2.Profile

/-! Explicit growth lemmas. The powers of ell can be absorbed with uniform constants. -/
namespace BSV2.Cost
open Real Filter Asymptotics
variable {ε : ℝ}

theorem sqrt_to_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  exact (eventually_ge_atTop (k*k)).mono fun _ h => Nat.le_sqrt.mpr h

theorem H_to_top : Tendsto H atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [sqrt_to_top.eventually (eventually_ge_atTop (2^k))] with n h
  by_contra! he
  have hh : n.sqrt < 2^(H n) := Boundary.power_height rfl
  exact (Nat.not_le.mpr hh) ((Nat.pow_le_pow_right (by decide) he.le).trans h)

theorem ell_to_top : Tendsto ell atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [H_to_top.eventually (eventually_ge_atTop (2^k))] with n h
  by_contra! he
  exact (Nat.not_le.mpr (height_lt n)) ((Nat.pow_le_pow_right (by decide) he.le).trans h)

theorem sqrt_lower {n : ℕ} (hn : 0 < n) : 2^(H n - 1) ≤ n.sqrt := by
  rw [H,Nat.add_sub_cancel]
  exact Nat.pow_log_le_self _ (Nat.sqrt_pos.mpr hn).ne'

theorem H_lower (n : ℕ) : 2^(ell n-2) ≤ H n := by
  have hh := H_pos n
  rcases eq_or_lt_of_le (show 1 ≤ H n from hh) with h|h
  · simp [ell,← h]
  · have hl := Nat.pow_pred_clog_lt_self 2 h
    rw [ell,show Nat.clog 2 (H n)+1-2 = (Nat.clog 2 (H n)).pred by rw [Nat.pred_eq_sub_one]; omega]
    exact hl.le

theorem power_absorb (C : ℝ) (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ a : ℕ in atTop, C*(a:ℝ)^k ≤ r^a := by
  have h : (fun a : ℕ => (a:ℝ)^k) =o[atTop] (fun a => r^a) :=
    isLittleO_pow_const_const_pow_of_one_lt k hr
  have hC : 0 < |C|+1 := by positivity
  have hp := h.bound (inv_pos.mpr hC)
  filter_upwards [hp] with a ha
  have hr' : 0 < r := by linarith
  simp only [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (a:ℝ)^k),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ r^a)] at ha
  have h1 := mul_le_mul_of_nonneg_left ha hC.le
  rw [← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at h1
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1)
    (by positivity)).trans h1

theorem power_absorb_nat (C k : ℕ) :
    ∀ᶠ a : ℕ in atTop, C*a^k ≤ 2^a := by
  filter_upwards [power_absorb (C:ℝ) k (by norm_num : (1:ℝ) < 2)] with a ha
  exact_mod_cast ha

theorem ell_absorb (he : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(ell n:ℝ)^k ≤ (H n:ℝ)^ε := by
  have hr := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (show 0 < ε/2 by positivity)
  filter_upwards [ell_to_top.eventually (power_absorb C k hr),
    ell_to_top.eventually (eventually_ge_atTop 4)] with n hn he4
  apply hn.trans
  have hu : (2:ℝ)^(ell n-2) ≤ H n := by exact_mod_cast H_lower n
  have hx : (ell n:ℝ) ≤ 2*((ell n-2:ℕ):ℝ) := by
    exact_mod_cast (show ell n ≤ 2*(ell n-2) by omega)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  calc
    _ ≤ (2:ℝ)^(((ell n - 2 : ℕ):ℝ) * ε) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    _ ≤ _ := by
      rw [Real.rpow_natCast_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hu he.le

theorem ell_absorb_nat (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*ell n^k ≤ H n := by
  filter_upwards [ell_absorb (by norm_num : (0:ℝ)<1) C k] with n hn
  rw [Real.rpow_one] at hn
  exact_mod_cast hn

theorem H_absorb_nat (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*H n^k ≤ n.sqrt := by
  filter_upwards [H_to_top.eventually (power_absorb_nat (2*C) k),
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hh := H_pos n
  have h2 : 2^H n = 2*2^(H n-1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
  rw [h2, Nat.mul_assoc] at hn
  exact (Nat.le_of_mul_le_mul_left hn (by decide)).trans (sqrt_lower hn')

theorem short_absorb (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2^(C*ell n^k) ≤ n.sqrt := by
  filter_upwards [ell_absorb_nat (C+1) k, eventually_ge_atTop (1:ℕ)] with n h hn
  have hp : 0 < ell n ^ k := Nat.pow_pos (ell_pos n)
  rw [Nat.add_mul,Nat.one_mul] at h
  exact (Nat.pow_le_pow_right (by decide) (by omega : C*ell n^k ≤ H n-1)).trans (sqrt_lower hn)

theorem H_eps_of_ell (k : ℕ) (he : 0 < ε) :
    (fun n => (ell n:ℝ)^k) =o[atTop] (fun n => (H n:ℝ)^ε) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [ell_absorb he c⁻¹ k] with n hn
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (ell n:ℝ)^k),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (H n:ℝ)^ε)]
  exact (inv_mul_le_iff₀ hc).mp hn

end BSV2.Cost

