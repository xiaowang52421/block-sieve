import BSV2.LunaRateAPRDivisors

/-! The conductors above the cutoff divide only a small fraction of the
squarefree modulus's divisors. -/
namespace BSV2.Primes
open Finset
noncomputable section

theorem multiples_card {W c : ℕ} (hs : Squarefree W) (hc : 0 < c) (hcW : c ∣ W) :
    (W.divisors.filter fun D => c ∣ D).card ≤ (W/c).divisors.card := by
  have hq : W/c ≠ 0 := by
    have h : 0 < W/c := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hcW) hc
    exact h.ne'
  calc
    _ ≤ ((W/c).divisors.image fun a => c*a).card := card_le_card (by
      intro D hD
      obtain ⟨hDW,hcD⟩ := mem_filter.mp hD
      have hdw := Nat.dvd_of_mem_divisors hDW
      have hdw' : D/c ∣ W/c := (Nat.div_dvd_div_iff_right hcD hcW).mpr hdw
      exact mem_image.mpr ⟨D/c, Nat.mem_divisors.mpr ⟨hdw',hq⟩,
        Nat.mul_div_cancel' hcD⟩)
    _ ≤ _ := card_image_le

theorem sparse_multiples {W c t : ℕ} (hs : Squarefree W)
    (hsml : ∀ p ∈ W.primeFactors, p ≤ 2^(2*bits t)) (hc : cutoff t < c) :
    2^(12*bits t) * (W.divisors.filter fun D => c ∣ D).card ≤ W.divisors.card := by
  by_cases hcW : c ∣ W
  · have hcpos : 0 < c := (Nat.zero_le _).trans_lt hc
    have hcm : c ∈ W.divisors := Nat.mem_divisors.mpr ⟨hcW,hs.ne_zero⟩
    exact (Nat.mul_le_mul (large_conductor_card hs hsml hc hcW)
      (multiples_card hs hcpos hcW)).trans_eq (complement_card_eq hs hcm).symm
  · have he : (W.divisors.filter fun D => c ∣ D) = ∅ := by
      ext D
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hD,hd⟩
      exact hcW (hd.trans (Nat.dvd_of_mem_divisors hD))
    rw [he, card_empty, mul_zero]
    exact Nat.zero_le _

end
end BSV2.Primes

