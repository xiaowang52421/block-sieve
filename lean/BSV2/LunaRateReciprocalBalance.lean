import BSV2.Balance
import BSV2.LunaRateReciprocal

namespace BSV2.RAM.Main
open Cost Filter
noncomputable section

theorem balanced_reciprocal_bounds (n d : ℕ) (hd : 4 ≤ d)
    (hs : Resolution n (balanced n 1 d)) :
    (n.sqrt:ℝ)/(H n:ℝ)^(1/(d:ℝ)) ≤ (balanced n 1 d:ℝ) ∧
      (balanced n 1 d:ℝ) ≤ 8*(n.sqrt:ℝ)/(H n:ℝ)^(1/(d:ℝ)) := by
  have hd' : 0 < d := by omega
  have hn : 0 < n := Nat.sqrt_pos.mp (by have := hs.1.trans hs.2.1; omega)
  have hm : H n ≤ n.sqrt := by
    unfold H
    have := Nat.log_lt_self 2 (Nat.sqrt_pos.mpr hn).ne'
    omega
  have hg := group_le_height n hd' (by omega : 1 ≤ d)
  have hg' : groupSize n 1 d ≤ n.sqrt := hg.trans hm
  have hb := group_bounds n hd' (show (1/(d:ℝ)) = (1:ℕ)/(d:ℝ) by norm_num)
    (show (1/(d:ℝ)) ≤ 1 by
      apply (div_le_iff₀ (by exact_mod_cast hd')).2
      simpa using (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
  obtain ⟨hlo,hhi⟩ := ceil_size n 1 d
  have h₁ : (n.sqrt:ℝ) ≤ (groupSize n 1 d:ℝ)*(balanced n 1 d:ℝ) := by exact_mod_cast hlo
  have h₂ : (groupSize n 1 d:ℝ)*(balanced n 1 d:ℝ) ≤ 2*(n.sqrt:ℝ) := by
    exact_mod_cast (show groupSize n 1 d * balanced n 1 d ≤ 2*n.sqrt by omega)
  have hp : 0 < (H n:ℝ)^(1/(d:ℝ)) := by have := H_pos n; positivity
  constructor
  · apply (div_le_iff₀ hp).2
    calc
      _ ≤ (groupSize n 1 d:ℝ)*(balanced n 1 d:ℝ) := h₁
      _ ≤ (balanced n 1 d:ℝ)*(H n:ℝ)^(1/(d:ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hb.1 (by positivity)
  · apply (le_div_iff₀ hp).2
    have h₃ := mul_le_mul_of_nonneg_left hb.2 (show (0:ℝ) ≤ balanced n 1 d by positivity)
    nlinarith only [h₂,h₃]

theorem balanced_reciprocal_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 4 ≤ d →
      Resolution n (balanced n 1 d) ∧
      (n.sqrt:ℝ)/(H n:ℝ)^(1/(d:ℝ)) ≤ (balanced n 1 d:ℝ) ∧
      (balanced n 1 d:ℝ) ≤ 8*(n.sqrt:ℝ)/(H n:ℝ)^(1/(d:ℝ)) := by
  filter_upwards [resolution_eventually] with n hn
  intro d hd
  have h := hn 1 d (by omega) (by omega)
  exact ⟨h, balanced_reciprocal_bounds n d hd h⟩

end
end BSV2.RAM.Main
