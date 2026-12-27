import BSV2.LunaRateInputSRange
import BSV2.RAMPreamble

namespace BSV2.RAM.AtResolution

open Cost Real

noncomputable section

/-- The paper's interval also contains values not reached by a balanced selector. -/
theorem paperRange_not_surjective :
    PaperRange 65536 192 ∧ ∀ a : ℕ → ℕ, RAM.resolution a 65536 ≠ 192 := by
  have hm : Nat.sqrt 65536 = 256 := Nat.sqrt_eq 256
  have hh : H 65536 = 9 := by unfold H; rw [hm]; decide
  have hroot : (4/3:ℝ) ≤ (9:ℝ)^(1/4:ℝ) := by
    calc
      (4/3:ℝ) = ((4/3:ℝ)^4)^(1/4:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 4/3)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have hneg : (9:ℝ)^(-(1:ℝ)/4) ≤ 3/4 := by
    rw [show -(1:ℝ)/4 = -(1/4:ℝ) by ring, Real.rpow_neg (by norm_num)]
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4/3) hroot
    simpa only [one_div, inv_div, inv_inv] using hi
  constructor
  · unfold PaperRange
    rw [hm, hh]
    constructor
    · have := mul_le_mul_of_nonneg_left hneg (by norm_num : (0:ℝ)≤256)
      norm_num at *
      linarith
    · decide
  intro a
  have hs : shift 65536 1 (a 65536) ≤ 3 := by
    unfold shift
    rw [hh, Nat.mul_one]
    exact Nat.div_le_self _ _
  unfold RAM.resolution balanced groupSize
  rw [hm]
  generalize shift 65536 1 (a 65536) = q at *
  interval_cases q <;> decide

end

end BSV2.RAM.AtResolution
