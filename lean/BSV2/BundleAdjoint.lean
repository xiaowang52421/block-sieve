import BSV2.BundleAppend

/-! The transpose of each binary concatenation. A word contributes
to the natural index t through the complementary divisor of each slot. -/
namespace BSV2.Bundle
open Finset Radix
variable {n b P p a c d i w z t : ℕ}

def returns (b n P c w t : ℕ) : ZMod b :=
  ∑ d ∈ P.divisors, if c*d=t then readBack b n P d w else 0

theorem return_one (b n c w t : ℕ) :
    returns b n 1 c w t = if c=t then (w % base n : ℕ) else 0 := by
  simp [returns,readBack,slot,Mixed.axes,Mixed.index,at_zero]

theorem return_zero (b n P c t : ℕ) : returns b n P c 0 t = 0 := by
  simp [returns,readBack,digit_zero]

theorem return_merge (hx : Clean (base n) b (slots n) w)
    (hy : Clean (base n) b (slots n) z) (hb : 2*b ≤ base n) (P c t : ℕ) :
    returns b n P c (trim (base n) b (w+z)) t = returns b n P c w t + returns b n P c z t := by
  unfold returns
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [readBack,hx.value hy hb]
  split <;> simp

namespace After

theorem complement (hp : After P p) (hd : d ∈ P.divisors) (hi : i ≤ a) :
    (P*p^a)/(p^i*d) = p^(a-i)*(P/d) := by
  rw [complement_split (hp.cut a) hd (pow_mem hp.prime hi),Nat.pow_div hi hp.prime.pos]

theorem route (hp : After P p) (b n w : ℕ) (hd : d ∈ P.divisors) (hi : i ≤ a) :
    readBack b n (P*p^a) (p^i*d) w =
      readBack b n P d (w / base n ^ delta n P (a-i)) := by
  rw [readBack,readBack,hp.complement hd hi,hp.step_slot n (dual_divisor hd) (Nat.sub_le ..),at_div]

theorem feed (hp : After P p) (b n a c w t : ℕ) :
    returns b n (P*p^a) c w t =
      ∑ i ∈ range (a+1), returns b n P (c*p^i) (w/base n^delta n P (a-i)) t := by
  rw [returns,(hp.cut a).sum,Nat.sum_divisors_prime_pow hp.prime]
  refine sum_congr rfl fun i hi => sum_congr rfl fun d hd => ?_
  rw [hp.route b n w hd (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.mul_assoc c]

theorem transpose (hp : After P p) (b n a c w t : ℕ) :
    returns b n (P*p^(a+1)) c w t =
      returns b n (P*p^a) c (w/base n^(span n P+1)) t +
        returns b n P (c*p^(a+1)) w t := by
  rw [hp.feed,hp.feed b n a,sum_range_succ,Nat.sub_self,
    show delta n P 0 = 0 by simp [delta],pow_zero,Nat.div_one]
  apply congrArg (· + _)
  refine sum_congr rfl fun i hi => ?_
  have he : delta n P (a+1-i) = span n P+1+delta n P (a-i) := by
    rw [show a+1-i = (a-i)+1 by have := mem_range.mp hi; omega,delta,delta,Nat.succ_mul,Nat.add_comm]
  rw [he,pow_add,Nat.div_div_eq_div_mul]

end After
end BSV2.Bundle
