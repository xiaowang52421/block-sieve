import BSV2.APRSharp

/-! An averaged conductor estimate yields a single subproduct with many divisors. The complementary subproduct avoids any loss from restricting to the larger half. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

theorem large_modulus :
    ∀ᶠ t : ℕ in atTop, ∃ W : ℕ, Squarefree W ∧ W ≤ 2^span t ∧
      2^(4*t) ≤ W.divisors.card ∧ ∀ p ∈ W.primeFactors, p ≤ 2^(2*bits t) := by
  filter_upwards [enough_small] with t ht
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq ht
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp (hP h)).2
  refine ⟨∏ p ∈ P, p,?_,?_,hc ▸ divisors_lower hp,?_⟩
  · have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod hp] at h
  · calc
      _ ≤ ∏ _p ∈ P, 2^(2*bits t) := prod_le_prod fun p h => (Nat.mem_primesLE.mp (hP h)).1
      _ = _ := by rw [prod_const,hc,← pow_mul,span]; congr 1; ring
  · rw [Nat.primeFactors_prod hp]
    exact fun _ h => (Nat.mem_primesLE.mp (hP h)).1

theorem tail_complement (hw : 0 < W)
    (he : ∑ D ∈ W.divisors, tailBill X Y D ≤ (W.divisors.card:ℝ)*X/64) :
    ∃ D ∈ W.divisors, tailBill X Y D + tailBill X Y (W/D) ≤ (X:ℝ)/32 := by
  by_contra! hf
  have hn : W.divisors.Nonempty := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd W,hw.ne'⟩⟩
  have h := sum_lt_sum_of_nonempty hn hf
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,Nat.sum_div_divisors W (tailBill X Y)] at h
  linarith only [he,h]

theorem tail_extract (hw : 0 < W) (hc : 2^(4*t) ≤ W.divisors.card)
    (hd : ∀ D ∈ W.divisors, W.divisors.card ≤ D.divisors.card * (W/D).divisors.card)
    (he : ∑ D ∈ W.divisors, tailBill X Y D ≤ (W.divisors.card:ℝ)*X/64) :
    ∃ D ∈ W.divisors, 2^(2*t) ≤ D.divisors.card ∧ tailBill X Y D ≤ (X:ℝ)/32 := by
  obtain ⟨D,hD,h⟩ := tail_complement hw he
  by_cases hi : 2^(2*t) ≤ D.divisors.card
  · exact ⟨D,hD,hi,by linarith only [h,tailBill_nonneg X Y (W/D)]⟩
  have h' := Nat.mem_divisors.mp hD
  refine ⟨W/D,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h'.1,h'.2⟩,?_,
    by linarith only [h,tailBill_nonneg X Y D]⟩
  by_contra! hl
  have hf := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hi) hl
  rw [← pow_add,show 2*t+2*t=4*t by omega] at hf
  exact hf.not_ge (hc.trans (hd D hD))

end

end BSV2.Primes
