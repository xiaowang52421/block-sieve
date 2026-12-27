import BSV2.LunaRateMid

namespace BSV2.Grid
open Filter Asymptotics
noncomputable section

theorem midSum_little (a : ℕ) (N : ℕ → ℕ) (hN : ∀ᶠ n : ℕ in atTop, N n ≤ midSize n) :
    (fun n : ℕ => ((a*(N n+H n+1):ℕ):ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have hd : 0 < c/((a:ℝ)+1) := div_pos hc (by positivity)
  have hh := (midSize_little.add height_little).bound hd
  filter_upwards [hh,hN] with n hn hN'
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn ⊢
  push_cast
  have hn' : (N n:ℝ) ≤ midSize n := by exact_mod_cast hN'
  have ha : (a:ℝ)*(c/((a:ℝ)+1)) ≤ c := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (a:ℝ)+1)).2
    nlinarith
  have h' := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) a)
  have h'' := mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ n.sqrt by positivity)
  nlinarith only [hn',h',h'',Nat.cast_nonneg (α:=ℝ) a,
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) a)]

end
end BSV2.Grid
