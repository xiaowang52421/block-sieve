import BSV2.APRSharp

/-! Exponential room for the counting and prime-power losses with log X linear in the span. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

theorem sharp_room :
    ∀ᶠ t : ℕ in atTop, height t+1 ≤ t^3 ∧ 7 ≤ 2^height t ∧
      128*2^span t*height t ≤ 2^(6*span t) ∧ 32*t^6 < 2^t := by
  filter_upwards [eventually_ge_atTop (1:ℕ),exponent_fits 12 (by decide),
    power_absorb_nat 128 3,power_absorb_nat 64 6] with t ht hh hp hb
  have hs := span_lower t
  have h : height t + 1 ≤ t^3 := by
    unfold height
    have ho : 12*span t ≤ (12*span t)^2 := Nat.le_self_pow (by decide) _
    omega
  have ht6 : 1 ≤ t^6 := Nat.one_le_pow _ _ ht
  refine ⟨h,?_,?_,by omega⟩
  · have hg : 3 ≤ height t := by unfold height; omega
    exact (show 7 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) hg)
  · rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 128 (Nat.le_of_succ_le h)).trans hp)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sharp_counting {H : ℕ} (hh : height t+1 ≤ t^3) (hp : 32*t^6 < 2^t)
    (hH : H ≤ 2^t) :
    8*height t*(4*H)*(height t+1) < 2^(2*t) := by
  calc
    _ ≤ 8*t^3*(4*2^t)*(t^3) := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_of_succ_le hh)) (Nat.mul_le_mul_left _ hH)) hh
    _ = 32*t^6*2^t := by ring
    _ < 2^t * 2^t := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← pow_add,two_mul]

theorem bill_split (D X Y : ℕ) :
    (∑ c ∈ D.divisors, bill X c) =
      (∑ c ∈ D.divisors, if c ≤ Y then bill X c else 0) + tailBill X Y D := by
  rw [tailBill,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : c ≤ Y
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  · rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add]

end

end BSV2.Primes
