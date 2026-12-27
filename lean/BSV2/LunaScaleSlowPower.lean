import BSV2.LunaScaleSlowLog

/-! A logarithmically growing denominator leaves the height power unbounded. -/
namespace BSV2.Cost
open Real Filter

noncomputable section

theorem slow_exponent_bound (j : ℕ → ℕ) {C : ℝ}
    (hb : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ C * Real.log (ell n : ℝ)) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2*K*j n+2 ≤ ell n := by
  let D : ℝ := (2*(K:ℝ)+1)*(|C|+1)
  have hD : 0 < D := by dsimp only [D]; positivity
  filter_upwards [log_ell_small (show 0 < 1/(2*D) by positivity), hb,
    ell_to_top.eventually (eventually_ge_atTop 4)] with n hn hj he
  have hl : 0 ≤ Real.log (ell n : ℝ) := Real.log_nonneg (by exact_mod_cast ell_pos n)
  have hj' : (j n : ℝ) ≤ (|C|+1)*Real.log (ell n : ℝ) :=
    hj.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hl)
  have h₁ : 2*(K:ℝ)*(j n:ℝ) ≤ D*Real.log (ell n : ℝ) := by
    calc
      _ ≤ (2*(K:ℝ)+1)*((|C|+1)*Real.log (ell n : ℝ)) :=
        mul_le_mul (by linarith) hj' (by positivity) (by positivity)
      _ = _ := by dsimp only [D]; ring
  have h₂ : D*Real.log (ell n : ℝ) ≤ (ell n : ℝ)/2 := by
    calc
      _ ≤ D*(1/(2*D)*(ell n : ℝ)) := mul_le_mul_of_nonneg_left hn hD.le
      _ = _ := by field_simp
  have he' : (4:ℝ) ≤ ell n := by exact_mod_cast he
  have hh : 2*(K:ℝ)*(j n:ℝ)+2 ≤ (ell n:ℝ) := by linarith
  exact_mod_cast hh

theorem height_rpow_slow (j : ℕ → ℕ) {C : ℝ}
    (hj : ∀ᶠ n : ℕ in atTop, 1 ≤ j n)
    (hb : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ C * Real.log (ell n : ℝ)) :
    Tendsto (fun n => (H n : ℝ)^((1:ℝ)/(2*(j n:ℝ)))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ)<2)
  filter_upwards [hj,slow_exponent_bound j hb K] with n hn he
  have hH : (2:ℝ)^(2*K*j n) ≤ (H n:ℝ) := by
    have hh : 2^(2*K*j n) ≤ H n :=
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*K*j n ≤ ell n-2)).trans (H_lower n)
    exact_mod_cast hh
  have heq : ((2:ℝ)^(2*K*j n))^((1:ℝ)/(2*(j n:ℝ))) = (2:ℝ)^K := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hn' : (j n : ℝ) ≠ 0 := by exact_mod_cast (show j n ≠ 0 by omega)
    have hmul : ((2*K*j n:ℕ):ℝ) * ((1:ℝ)/(2*(j n:ℝ))) = K := by
      push_cast
      field_simp
    rw [hmul,Real.rpow_natCast]
  exact hK.le.trans (heq.symm.le.trans
    (Real.rpow_le_rpow (by positivity) hH (by positivity)))

end
end BSV2.Cost


