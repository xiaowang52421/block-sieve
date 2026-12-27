import BSV2.APRSharp

/-! Exchange the divisor and conductor sums before applying the mean bound. -/
namespace BSV2.Primes
open Finset
noncomputable section
open scoped Classical

private theorem tail_expand {X Y W D : ℕ} (hW : 0 < W) (hd : D ∈ W.divisors) :
    tailBill X Y D = ∑ c ∈ Icc 1 W, if Y < c ∧ c ∣ D then bill X c else 0 := by
  have hDW := Nat.dvd_of_mem_divisors hd
  have hD : D ≠ 0 := by
    intro he
    subst D
    have := Nat.eq_zero_of_zero_dvd hDW
    omega
  calc
    _ = ∑ c ∈ D.divisors, if Y < c ∧ c ∣ D then bill X c else 0 := by
      unfold tailBill
      apply sum_congr rfl
      intro c hc
      simp only [Nat.dvd_of_mem_divisors hc, and_true]
    _ = _ := by
      apply sum_subset
      · intro c hc
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hc,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.dvd_of_mem_divisors hc)).trans
            (Nat.le_of_dvd hW hDW)⟩
      · intro c hc hn
        have : ¬ (Y < c ∧ c ∣ D) := fun h => hn (Nat.mem_divisors.mpr ⟨h.2,hD⟩)
        simp only [this, ↓reduceIte]

theorem tail_scaled {X Y W A : ℕ} (hW : 0 < W)
    (h : ∀ c, Y < c → A * (W.divisors.filter fun D => c ∣ D).card ≤ W.divisors.card) :
    (A:ℝ) * (∑ D ∈ W.divisors, tailBill X Y D) ≤
      (W.divisors.card:ℝ) * (∑ c ∈ Icc 1 W, bill X c) := by
  classical
  have hc (c : ℕ) :
      (∑ D ∈ W.divisors, if Y < c ∧ c ∣ D then bill X c else 0) =
        if Y < c then ((W.divisors.filter fun D => c ∣ D).card:ℝ) * bill X c else 0 := by
    by_cases hy : Y < c
    · simp only [hy, true_and, ↓reduceIte]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    · simp only [hy, false_and, ↓reduceIte, sum_const_zero]
  have he : (∑ D ∈ W.divisors, tailBill X Y D) =
      ∑ c ∈ Icc 1 W, if Y < c then
        ((W.divisors.filter fun D => c ∣ D).card:ℝ) * bill X c else 0 := by
    calc
      _ = ∑ D ∈ W.divisors, ∑ c ∈ Icc 1 W,
          if Y < c ∧ c ∣ D then bill X c else 0 := sum_congr rfl (fun _ hd => tail_expand hW hd)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun c _ => hc c)
  rw [he, mul_sum, mul_sum]
  apply sum_le_sum
  intro c hc'
  by_cases hy : Y < c
  · simp only [hy, ↓reduceIte, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h c hy)) (bill_nonneg ..)
  · simp only [hy, ↓reduceIte, mul_zero]
    exact mul_nonneg (by positivity) (bill_nonneg ..)

end
end BSV2.Primes

