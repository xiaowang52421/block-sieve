import BSV2.Uniform

/-! Compare the integer parameters with the logarithms in the stated rate. -/
namespace BSV2.Cost
open Filter Asymptotics Real
variable {ε : ℝ} {n k : ℕ}

private theorem literal_logs (hn : 0 < n) (hh : 2 ≤ H n) :
    (ell n:ℝ) ≤ 2*(1+Real.logb 2 (Real.logb 2 (n:ℝ))) ∧
      0 ≤ 1+Real.logb 2 (Real.logb 2 (n:ℝ)) ∧
      0 ≤ Real.logb 2 (n:ℝ) := by
  have hu : (H n:ℝ) ≤ Real.logb 2 n := by
    have hh' : (2:ℝ) ≤ H n := by exact_mod_cast hh
    linarith [(log_n_bounds hn).1, size_lower hn]
  have hp : (0:ℝ) < H n := by exact_mod_cast H_pos n
  have hlo := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) hp hu
  have hnon := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ H n by exact_mod_cast (show 1 ≤ H n by omega))
  have hcpos : 0 < Nat.clog 2 (H n) := Nat.clog_pos (by decide) (by omega)
  have hpow : (2:ℝ)^(Nat.clog 2 (H n)).pred < H n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < H n by omega)
  have hlog := Real.logb_lt_logb (show (1:ℝ)<2 by norm_num) (by positivity) hpow
  rw [log2pow] at hlog
  have heq : ((Nat.clog 2 (H n)).pred:ℝ)+1 = (Nat.clog 2 (H n):ℝ) := by
    exact_mod_cast Nat.succ_pred_eq_of_pos hcpos
  have hell : (ell n:ℝ) = (Nat.clog 2 (H n):ℝ)+1 := by simp [ell]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem literal_ell (k : ℕ) :
    (fun n : ℕ => (ell n:ℝ)^k) =O[atTop]
      (fun n : ℕ => (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  apply IsBigO.of_bound ((2:ℝ)^k)
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with n hh hn
  obtain ⟨he,hp,_⟩ := literal_logs (show 0<n by omega) hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (pow_nonneg hp _)]
  calc
    _ ≤ (2*(1+Real.logb 2 (Real.logb 2 (n:ℝ))))^k :=
      pow_le_pow_left₀ (by positivity) he _
    _ = _ := mul_pow ..

theorem literal_classical (k : ℕ) :
    (fun n : ℕ => target (1/4) n * (ell n:ℝ)^k) =O[atTop]
      (fun n : ℕ => goalRate (1/4) n * (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) :=
  (rate_compare (by norm_num : (0:ℝ) ≤ 1/4)).mul (literal_ell k)

theorem goalRate_compare_rev (he : 0 < ε) : goalRate ε =O[atTop] target ε := by
  apply IsBigO.of_bound (2*(2:ℝ)^ε)
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with n hh hn
  have hn' : 0 < n := by omega
  have hp : 0 ≤ Real.logb 2 (n:ℝ) := (literal_logs hn' hh).2.2
  have hr : (1:ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hn'
  have hs : (n:ℝ) ≤ ((n.sqrt:ℝ)+1)^2 := by
    have h := Nat.lt_succ_sqrt n
    exact_mod_cast (show n ≤ (n.sqrt+1)^2 by nlinarith)
  have hs' : √(n:ℝ) ≤ 2*(n.sqrt:ℝ) :=
    ((Real.sqrt_le_iff).2 ⟨by positivity,hs⟩).trans (by linarith)
  have hl : Real.logb 2 (n:ℝ) ≤ 2*(H n:ℝ) := (log_n_bounds hn').2.le
  have hu := Real.rpow_le_rpow hp hl he.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at hu
  unfold goalRate target
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2*(n.sqrt:ℝ))*((2:ℝ)^ε * (H n:ℝ)^ε) :=
      mul_le_mul hs' hu (by positivity) (by positivity)
    _ = _ := by ring

end BSV2.Cost
