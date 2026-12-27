import BSV2.RAMEndpoint

/-! At the endpoint of the shear hypothesis the denominator H gives the unshifted resolution exactly. Its value is computed by the machine. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

def heightSelector : Expr := .save computeRoot computeHeight

theorem height_den : Denominator H heightSelector := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  refine ⟨H_pos n,fun m s B hw => ?_⟩
  have h := height_le hn
  exact (Expr.save_ok (root_ok m s (scale_small hw).1) (height_ok m (push s n) hn hw)).mono
    (by omega)

theorem height_resolution (n : ℕ) : resolution H n = n.sqrt := by
  have h : Nat.log 2 (H n) < H n := Nat.log_lt_self _ (H_pos n).ne'
  simp only [resolution,balanced,groupSize,shift,mul_one,Nat.div_eq_of_lt h,pow_zero,
    Nat.add_sub_cancel,Nat.div_one]

theorem height_alpha : ∀ᶠ n : ℕ in atTop, Job.alpha H n ≤ 1 := by
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 4)] with n hn
  have h : (4:ℝ) ≤ H n := by exact_mod_cast hn
  unfold Job.alpha
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h]

theorem height_power (n : ℕ) : (H n:ℝ)^(1/(H n:ℝ)) ≤ 2 := by
  have h : (0:ℝ) < H n := by exact_mod_cast H_pos n
  have h₂ : (H n:ℝ) ≤ (2:ℝ)^(H n) := by exact_mod_cast (Nat.lt_two_pow_self (n:=H n)).le
  refine (Real.rpow_le_rpow h.le h₂ (by positivity : (0:ℝ) ≤ 1/(H n:ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by norm_num),mul_one_div_cancel h.ne',Real.rpow_one]

theorem height_time {t : ℕ → ℕ} {k : ℕ} (h : Budgeted H k t) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (t n:ℝ) ≤ (C:ℝ)*(n.sqrt:ℝ)*(ell n:ℝ)^k := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*2,?_⟩
  filter_upwards [hC] with n hn
  unfold rateScale at hn
  refine hn.trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (height_power n) (by positivity : 0 ≤ (n.sqrt:ℝ)))
    (by positivity : (0:ℝ) ≤ C)) (by positivity : (0:ℝ) ≤ (ell n:ℝ)^k)).trans_eq (by ring)

end BSV2.RAM.Main
