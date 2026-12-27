import BSV2.LunaScaleSlowPower

/-! An integer power bound is sufficient for the logarithmic hypothesis. -/
namespace BSV2.Cost
open Real Filter

noncomputable section

theorem height_rpow_slow_pow (j : ℕ → ℕ)
    (hj : ∀ᶠ n : ℕ in atTop, 1 ≤ j n)
    (hb : ∀ᶠ n : ℕ in atTop, 2^(j n) ≤ ell n) :
    Tendsto (fun n => (H n : ℝ)^((1:ℝ)/(2*(j n:ℝ)))) atTop atTop := by
  apply height_rpow_slow j hj (C:=1 / Real.log 2)
  filter_upwards [hb] with n hn
  have hn' : (2:ℝ)^(j n) ≤ (ell n:ℝ) := by exact_mod_cast hn
  have hl : (j n:ℝ)*Real.log 2 ≤ Real.log (ell n:ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hn'
  calc
    _ ≤ Real.log (ell n:ℝ) / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl
    _ = _ := by ring

end
end BSV2.Cost
