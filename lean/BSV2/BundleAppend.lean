import BSV2.BundleProduct

/-! A binary recurrence for every table row. The lower part is reused
from j/p and the upper part is an earlier row of j. This also covers
the case in which division by p removes a whole prime axis. -/
namespace BSV2.Bundle
open Finset Mixed ArithmeticFunction
open Boundary (tau)
variable {n b P p a d i j c : ℕ}

structure After (P p : ℕ) : Prop where
  positive : 0<P
  prime : p.Prime
  next : ∀ q ∈ P.primeFactors, q<p

def delta (n P i : ℕ) := i*(span n P+1)

theorem index_pow (hp : p.Prime) (hi : i ≤ a) : index (axes (p^a)) (p^i) = i := by
  by_cases ha : a=0
  · subst a
    simp [axes,index,Nat.eq_zero_of_le_zero hi]
  simp [axes,index,Nat.primeFactors_prime_pow ha hp,hp.factorization_pow]

theorem pow_mem (hp : p.Prime) (hi : i ≤ a) : p^i ∈ (p^a).divisors :=
  Nat.mem_divisors.mpr ⟨pow_dvd_pow p hi,pow_ne_zero _ hp.ne_zero⟩

theorem prefix_one (n c : ℕ) (f : ℕ → ZMod b) :
    prefixWord n 1 c f = (f c).val := by
  simp [prefixWord,Radix.sparse,slot,axes,index]

namespace After

theorem cut (hp : After P p) (a : ℕ) : Cut (P*p^a) P (p^a) := by
  refine ⟨hp.positive,Nat.pow_pos hp.prime.pos,rfl,?_⟩
  intro r hr q hq
  by_cases h : a=0
  · simp [h] at hq
  rw [Nat.primeFactors_prime_pow h hp.prime,mem_singleton] at hq
  exact hq ▸ hp.next _ hr

theorem step_slot (hp : After P p) (n : ℕ) (hd : d ∈ P.divisors) (hi : i ≤ a) :
    slot n (P*p^a) (p^i*d) = delta n P i + slot n P d := by
  rw [(hp.cut a).slot_split n hd (pow_mem hp.prime hi),index_pow hp.prime hi,
    cardFactors_pow,cardFactors_apply_prime hp.prime,delta]
  ring

theorem full (hp : After P p) (n a c : ℕ) (f : ℕ → ZMod b) :
    prefixWord n (P*p^a) c f =
      ∑ i ∈ range (a+1), prefixWord n P (c*p^i) f * base n ^ delta n P i := by
  rw [prefixWord,Radix.sparse,(hp.cut a).sum,Nat.sum_divisors_prime_pow hp.prime]
  refine sum_congr rfl fun i hi => ?_
  rw [prefixWord,Radix.sparse,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [hp.step_slot n hd he,pow_add,Nat.mul_assoc c]
  ring

theorem binary (hp : After P p) (n a c : ℕ) (f : ℕ → ZMod b) :
    prefixWord n (P*p^(a+1)) c f =
      prefixWord n (P*p^a) c f +
        prefixWord n P (c*p^(a+1)) f * base n ^ delta n P (a+1) := by
  rw [hp.full,hp.full n a,sum_range_succ]

end After
end BSV2.Bundle
