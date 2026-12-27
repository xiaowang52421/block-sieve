import BSV2.APRSharp

/-! Divisor dilution for large conductors of a squarefree modulus. -/
namespace BSV2.Primes
open Finset
noncomputable section

theorem complement_card_eq {W D : ℕ} (hs : Squarefree W) (hd : D ∈ W.divisors) :
    W.divisors.card = D.divisors.card * (W/D).divisors.card := by
  have hm : D * (W/D) = W := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hsq : Squarefree (D * (W/D)) := hm.symm ▸ hs
  have hc := Nat.coprime_of_squarefree_mul hsq
  calc
    W.divisors.card = (D * (W/D)).divisors.card :=
      congrArg (fun n : ℕ => n.divisors.card) hm.symm
    _ = _ := hc.card_divisors_mul

theorem complement_card {W D : ℕ} (hs : Squarefree W) (hd : D ∈ W.divisors) :
    W.divisors.card ≤ D.divisors.card * (W/D).divisors.card :=
  (complement_card_eq hs hd).le
theorem large_conductor_card {W c t : ℕ} (hs : Squarefree W)
    (hsml : ∀ p ∈ W.primeFactors, p ≤ 2^(2*bits t)) (hc : cutoff t < c)
    (hcW : c ∣ W) : 2^(12*bits t) ≤ c.divisors.card := by
  have hcs : Squarefree c := hs.squarefree_of_dvd hcW
  have hsub : c.primeFactors ⊆ W.primeFactors := Nat.primeFactors_mono hcW hs.ne_zero
  have hcard : 12*bits t ≤ c.primeFactors.card := by
    by_contra! h
    have hle : c ≤ 2^(2*bits t*c.primeFactors.card) := by
      calc
        c = ∏ p ∈ c.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hcs).symm
        _ ≤ ∏ _p ∈ c.primeFactors, 2^(2*bits t) :=
          prod_le_prod (fun p hp => hsml p (hsub hp))
        _ = _ := by rw [prod_const, ← pow_mul]
    have he : 2*bits t*c.primeFactors.card ≤ 24*bits t^2 := by
      calc
        _ ≤ (2*bits t)*(12*bits t) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    exact (Nat.not_lt_of_ge (hle.trans (Nat.pow_le_pow_right (by decide) he))) hc
  have hlow := divisors_lower (P:=c.primeFactors)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hcs] at hlow
  exact (Nat.pow_le_pow_right (by decide) hcard).trans hlow

end
end BSV2.Primes



