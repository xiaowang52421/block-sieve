import BSV2.RAMTraverse
import BSV2.BoundaryObserved
import BSV2.BoundaryPrefix

/-! Sorted prime rows have a canonical index. Consecutive rows carry
the exact prefix product and the corresponding number of divisors. -/
namespace BSV2.RAM.Factors
open Finset Boundary
variable {v k p q a n : ℕ}

def before (v k : ℕ) := v.primeFactors.filter (· ≤ k)
def rank (v k : ℕ) := (before v k).card
def Next (v k p : ℕ) :=
  p ∈ v.primeFactors ∧ k < p ∧ ∀ q ∈ v.primeFactors, k < q → p ≤ q

theorem before_zero (v : ℕ) : before v 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  exact (Nat.prime_of_mem_primeFactors h).pos.not_ge h'

theorem rank_zero (v : ℕ) : rank v 0 = 0 := by rw [rank,before_zero,card_empty]

theorem rank_mono (v : ℕ) (h : k ≤ p) : rank v k ≤ rank v p :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans h⟩)

theorem rank_le (v k : ℕ) : rank v k ≤ v.primeFactors.card :=
  card_le_card (filter_subset _ _)

theorem card_le (hv : 0 < v) : v.primeFactors.card ≤ v := by
  have h : v.primeFactors ⊆ v.primesLE := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hv hd,h⟩
  exact (card_le_card h).trans (prime_count_le v)

theorem rank_bound (hv : 0 < v) (k : ℕ) : rank v k ≤ v := (rank_le ..).trans (card_le hv)

theorem rank_next (h : Next v k p) : rank v p = rank v k + 1 := by
  obtain ⟨hp,hlt,hn⟩ := h
  have e : before v p = insert p (before v k) := by
    ext q
    simp only [before,mem_filter,mem_insert]
    constructor
    · rintro ⟨hq,hu⟩
      rcases le_or_gt q k with h|h
      · exact Or.inr ⟨hq,h⟩
      · exact Or.inl (le_antisymm hu (hn q hq h))
    · rintro (rfl|⟨hq,h⟩)
      · exact ⟨hp,le_rfl⟩
      · exact ⟨hq,h.trans hlt.le⟩
  have hno : p ∉ before v k := fun hx => hlt.not_ge (mem_filter.mp hx).2
  rw [rank,e,card_insert_of_notMem hno,rank]

theorem no_change (h : ∀ p ∈ v.primeFactors, p ≤ q → p ≤ k) (hl : k ≤ q) :
    before v q = before v k := by
  ext p
  simp only [before,mem_filter]
  exact ⟨fun x => ⟨x.1,h p x.1 x.2⟩,fun x => ⟨x.1,x.2.trans hl⟩⟩

theorem power_le (hv : 0 < v) (hp : p.Prime) (ha : a ≤ v.factorization p) : p^a ≤ v :=
  Nat.le_of_dvd hv ((hp.pow_dvd_iff_le_factorization hv.ne').mpr ha)

theorem exponent_le (hv : 0 < v) (hp : p.Prime) : v.factorization p < v :=
  (Nat.lt_pow_self hp.one_lt).trans_le (power_le hv hp le_rfl)

theorem prefix_le (hv : 0 < v) (k : ℕ) : prefixProd v k ≤ v :=
  Nat.le_of_dvd hv (prefix_dvd hv k)

theorem count_le (hv : 0 < v) (k : ℕ) : tau (prefixProd v k) ≤ v :=
  (Nat.card_divisors_le_self _).trans (prefix_le hv k)

theorem partial_le (hv : 0 < v) (h : Next v k p) (ha : a ≤ v.factorization p) :
    p^a*prefixProd v k ≤ v ∧ (a+1)*tau (prefixProd v k) ≤ v := by
  obtain ⟨hp,hk,hn⟩ := h
  have h₁ := prefix_le hv p
  have h₂ := count_le hv p
  rw [prefix_next hp hk hn] at h₁
  rw [tau_next hp hk hn] at h₂
  exact ⟨(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Nat.prime_of_mem_primeFactors hp).pos ha)).trans h₁,
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ ha)).trans h₂⟩

end BSV2.RAM.Factors
