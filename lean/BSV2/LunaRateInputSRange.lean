import BSV2.LunaRateInputS

namespace BSV2.RAM.AtResolution

open Cost Filter Real

noncomputable section

/-- The interval of resolutions in the paper. -/
def PaperRange (n S : ℕ) : Prop :=
  (n.sqrt : ℝ) * (H n : ℝ)^(-(1 : ℝ)/4) ≤ (S : ℝ) ∧ S ≤ n.sqrt

theorem paperRange_resolution :
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S → Resolution n S := by
  filter_upwards [H_absorb_nat 32 1] with n hn
  rw [pow_one] at hn
  intro S hs
  have hh : (0:ℝ) < H n := by exact_mod_cast H_pos n
  have he := Real.rpow_le_rpow_of_exponent_le (one_height n)
    (show (-1:ℝ) ≤ -(1:ℝ)/4 by norm_num)
  rw [Real.rpow_neg_one] at he
  have hm : (n.sqrt : ℝ) / (H n : ℝ) ≤ (S : ℝ) := by
    calc
      _ = (n.sqrt:ℝ) * (H n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one]; ring
      _ ≤ (n.sqrt:ℝ) * (H n:ℝ)^(-(1:ℝ)/4) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.rpow_neg_one] using he) (by positivity)
      _ ≤ _ := hs.1
  have hm' : n.sqrt ≤ S*H n := by
    exact_mod_cast (div_le_iff₀ hh).1 hm
  refine ⟨?_, hs.2, ?_⟩
  · exact Nat.le_of_mul_le_mul_right (hn.trans hm') (H_pos n)
  · simpa only [Nat.mul_comm] using hm'

theorem inputAmount_le_terms {n S : ℕ} {α : ℝ} (hs : Resolution n S) :
    inputAmount n S α ≤
      2*((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/(S:ℝ)) := by
  have hp : 0 < S := by have := hs.1; omega
  have hm : (n.sqrt:ℝ)*(S:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_left _ hs.2.1).trans (Nat.sqrt_le n))
  have hd := (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<S)).2 hm
  have ha : 0 ≤ (S:ℝ)*(H n:ℝ)^(α-1/2) := by positivity
  unfold inputAmount
  linarith

end

end BSV2.RAM.AtResolution
