import BSV2.RAMRank

/-! The count is stored at the start of a page. Its zero row has prefix
product and divisor count one. Nonzero rows have indices 1,...,ω(v). -/
namespace BSV2.RAM.Factors
open Boundary Finset
variable {m w : Mem} {A i x y p e v k q a : ℕ}

def line (A i : ℕ) := A+1+4*i
structure Row (m : Mem) (A i x y p e : ℕ) : Prop where
  product : m (line A i) = x
  divisors : m (line A i+1) = y
  prime : m (line A i+2) = p
  exponent : m (line A i+3) = e

structure Past (m : Mem) (A v k : ℕ) : Prop where
  first : Row m A 0 1 1 0 0
  item : ∀ q ∈ v.primeFactors, q ≤ k →
    Row m A (rank v q) (prefixProd v q) (tau (prefixProd v q)) q (v.factorization q)
  lastProd : m (line A (rank v k)) = prefixProd v k
  lastTau : m (line A (rank v k)+1) = tau (prefixProd v k)

structure Book (m : Mem) (A v k : ℕ) : Prop extends Past m A v k where
  count : m A = rank v k

def used (a : ℕ) := if a=0 then 0 else 1

structure Current (m : Mem) (A v k p a : ℕ) : Prop extends Past m A v k where
  count : m A = rank v k + used a
  top : 0 < a → Row m A (rank v k+1) (p^a*prefixProd v k)
    ((a+1)*tau (prefixProd v k)) p a

theorem book_empty (v : ℕ) (hc : m A = 0) (hf : Row m A 0 1 1 0 0) :
    Book m A v 0 := by
  refine ⟨⟨hf,fun q hq h => ((Nat.prime_of_mem_primeFactors hq).pos.not_ge h).elim,?_,?_⟩,?_⟩
  · rw [rank_zero,prefix_zero,hf.product]
  · rw [rank_zero,prefix_zero,tau_one,hf.divisors]
  · rw [rank_zero,hc]

theorem Book.skip (h : Book m A v k) (hl : k ≤ q)
    (he : ∀ p ∈ v.primeFactors, p ≤ q → p ≤ k) : Book m A v q := by
  have eq := no_change he hl
  have hr : rank v q = rank v k := congrArg Finset.card eq
  have hx : prefixProd v q = prefixProd v k := by
    unfold before at eq
    rw [prefixProd,prefixProd,eq]
  exact ⟨⟨h.first, fun p hp hq => h.item _ hp (he _ hp hq),
    by rw [hr,hx,h.lastProd], by rw [hr,hx,h.lastTau]⟩,by rw [hr,h.count]⟩

theorem Book.start (h : Book m A v k) (p : ℕ) : Current m A v k p 0 :=
  ⟨h.toPast,by simpa [used] using h.count,fun ha => (Nat.lt_irrefl _ ha).elim⟩

theorem Current.zero (h : Current m A v k p 0) : Book m A v k :=
  ⟨h.toPast,by simpa [used] using h.count⟩

theorem Current.complete (h : Current m A v k p (v.factorization p)) (hn : Next v k p) :
    Book m A v p := by
  have he := rank_next hn
  obtain ⟨hp,hk,hmin⟩ := hn
  have ht := h.top (factorization_pos hp)
  rw [← he,← prefix_next hp hk hmin,← tau_next hp hk hmin] at ht
  refine ⟨⟨h.first,?_,ht.product,ht.divisors⟩,?_⟩
  · intro q hq hqp
    rcases le_or_gt q k with hqk|hqk
    · exact h.item q hq hqk
    · have e := le_antisymm hqp (hmin q hq hqk)
      subst q
      exact ht
  · rw [he,h.count,used,ite_eq_right (factorization_pos hp).ne']

theorem Current.successor (h : Current m A v k (k+1) (v.factorization (k+1))) :
    Book m A v (k+1) := by
  by_cases hp : k+1 ∈ v.primeFactors
  · exact h.complete ⟨hp,by omega,by intro q _ hq; omega⟩
  · have hz : v.factorization (k+1) = 0 := by
      exact Finsupp.notMem_support_iff.mp hp
    rw [hz] at h
    refine h.zero.skip (by omega) ?_
    intro q hq h'
    have : q ≠ k+1 := fun e => hp (e ▸ hq)
    omega

end BSV2.RAM.Factors
