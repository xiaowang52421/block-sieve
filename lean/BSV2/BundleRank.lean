import BSV2.BundleAdjoint
import BSV2.RAMFactorData

/-! Reference indexing for the prime rows already produced by the
segmented sieve. The zero row denotes the empty prefix. -/
namespace BSV2.Bundle
open Finset Boundary RAM.Factors
variable {v p q i k : ℕ}

def prime (v i : ℕ) :=
  ((insert 0 v.primeFactors).filter fun q => rank v q=i).sup id
def part (v i : ℕ) := prefixProd v (prime v i)
def rest (v i : ℕ) := tailProd v (prime v i)
def exponent (v i : ℕ) := v.factorization (prime v i)
def degree (v : ℕ) := v.primeFactors.card

theorem rank_strict (hq : q ∈ v.primeFactors) (hp : p < q) : rank v p < rank v q := by
  apply card_lt_card
  constructor
  · exact fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hp.le⟩
  · intro he
    exact hp.not_ge (mem_filter.mp (he (show q ∈ before v q from mem_filter.mpr ⟨hq,le_rfl⟩))).2

theorem prime_at (hp : p ∈ insert 0 v.primeFactors) : prime v (rank v p) = p := by
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun q hq => ?_
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    change q ≤ p
    rcases mem_insert.mp hq with rfl|hq
    · omega
    exact le_of_not_gt fun hh => (rank_strict hq hh).ne he.symm
  · exact le_sup (f:=id) (mem_filter.mpr ⟨hp,rfl⟩)

theorem prime_zero (v : ℕ) : prime v 0=0 := by
  simpa only [rank_zero] using prime_at (mem_insert_self 0 v.primeFactors)

theorem part_zero (v : ℕ) : part v 0=1 := by rw [part,prime_zero,prefix_zero]

theorem next_exists (hk : rank v p < degree v) : ∃ q, Next v p q := by
  let s := v.primeFactors.filter (p < ·)
  have hn : s.Nonempty := by
    by_contra! h
    have he : before v p = v.primeFactors := by
      apply filter_eq_self.mpr
      intro x hx
      exact le_of_not_gt fun hf => by
        have : x ∈ s := mem_filter.mpr ⟨hx,hf⟩
        simp [h] at this
    exact hk.ne (congrArg card he)
  have hp := mem_filter.mp (min'_mem s hn)
  exact ⟨s.min' hn,hp.1,hp.2,fun q hq h => min'_le _ _ (mem_filter.mpr ⟨hq,h⟩)⟩

theorem rank_prime (hi : i ≤ degree v) : rank v (prime v i) = i := by
  induction i with
  | zero => rw [prime_zero,rank_zero]
  | succ i ih =>
    have hi' := ih (by omega)
    obtain ⟨q,hq⟩ := next_exists (p:=prime v i) (by omega : rank v (prime v i)<degree v)
    have he := rank_next hq
    rw [hi'] at he
    have hh := prime_at (show q ∈ insert 0 v.primeFactors from mem_insert_of_mem hq.1)
    rw [he] at hh
    rw [hh,he]

theorem prime_next (hi : i < degree v) : Next v (prime v i) (prime v (i+1)) := by
  obtain ⟨q,hq⟩ := next_exists (p:=prime v i) (by rw [rank_prime hi.le]; exact hi)
  have he := rank_next hq
  rw [rank_prime hi.le] at he
  have hh := prime_at (show q ∈ insert 0 v.primeFactors from mem_insert_of_mem hq.1)
  rw [he] at hh
  rw [hh]
  exact hq

theorem rank_full (v : ℕ) : rank v v = degree v := by
  have he : before v v=v.primeFactors := filter_eq_self.mpr fun _ h =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h).2.2) (Nat.mem_primeFactors.mp h).2.1
  exact congrArg card he

theorem part_full (hv : 0 < v) : part v (degree v) = v := by
  apply prefix_eq_self hv
  intro q hq
  apply le_of_not_gt
  intro h
  have hh := rank_strict hq h
  rw [rank_prime le_rfl] at hh
  exact hh.not_ge (rank_le ..)

theorem row_cut (hv : 0 < v) (i : ℕ) : Cut v (part v i) (rest v i) := cut_at hv _

end BSV2.Bundle
