import BSV2.LunaRateInputSRange
import BSV2.Balance

/-! The integer balanced selector lies in the paper's full resolution interval. -/
namespace BSV2.RAM.AtResolution
open Cost Real
noncomputable section

theorem balanced_le_sqrt (n a d : ℕ) : balanced n a d ≤ n.sqrt := by
  have hp := group_pos n a d
  unfold balanced
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).2
  rw [Nat.succ_mul]
  have hh := Nat.le_mul_of_pos_right n.sqrt hp
  omega

theorem paperRange_balanced {a d : ℕ} (hd : 0<d) (ha : 4*a≤d) (n : ℕ) :
    PaperRange n (balanced n a d) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hb : (a:ℝ)/d ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ hd').2
    have hh : (4:ℝ)*a ≤ d := by exact_mod_cast ha
    linarith
  have hg := (group_bounds n hd (rfl : (a:ℝ)/d = (a:ℝ)/d)
    (hb.trans (by norm_num : (1:ℝ)/4≤1))).1
  have hg' : (groupSize n a d:ℝ) ≤ (H n:ℝ)^((1:ℝ)/4) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le (one_height n) hb)
  have hs : (n.sqrt:ℝ) ≤ (groupSize n a d:ℝ)*(balanced n a d:ℝ) := by
    exact_mod_cast (ceil_size n a d).1
  have hp : (0:ℝ)<(H n:ℝ)^((1:ℝ)/4) := by have := H_pos n; positivity
  refine ⟨?_,balanced_le_sqrt n a d⟩
  rw [show -(1:ℝ)/4 = -((1:ℝ)/4) by ring, Real.rpow_neg (by positivity),
    ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (groupSize n a d:ℝ)*(balanced n a d:ℝ) := hs
    _ ≤ (H n:ℝ)^((1:ℝ)/4)*(balanced n a d:ℝ) :=
      mul_le_mul_of_nonneg_right hg' (by positivity)
    _ = _ := mul_comm _ _

end
end BSV2.RAM.AtResolution
