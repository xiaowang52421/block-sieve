import BSV2.BundleIndex

/-! Every root word is the corresponding relative prefix vector with
one shift determined by the weight of the tail divisor. -/
namespace BSV2.Bundle
open Finset Mixed ArithmeticFunction
open Boundary (tau tau_pos)
variable {n b v P U d c i : ℕ}

def span (n P : ℕ) := step n * tau P

def prefixWord (n P c : ℕ) (f : ℕ → ZMod b) :=
  Radix.sparse (base n) P.divisors (fun d => (f (c*d)).val) (slot n P)

def row (n v P : ℕ) (f : ℕ → ZMod b) :=
  Radix.chunk (base n) (span n P) v.divisors (weights f) (slot n v)

theorem span_pos (n : ℕ) (hp : 0<P) : 0 < span n P := Nat.mul_pos (step_pos n) (tau_pos hp)

theorem index_injective {a : ℕ} (hd : d ∈ a.divisors) (hc : c ∈ a.divisors)
    (h : index (axes a) d = index (axes a) c) : d=c := by
  simpa only [value_index hd,value_index hc] using congrArg (BlockSieve.Digits.value (axes a)) h

namespace Cut

theorem slot_split (h : Cut v P U) (n : ℕ) (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    slot n v (c*d) = index (axes U) c * span n P + (cardFactors c + slot n P d) := by
  rw [slot,h.index_eq hd hc,slot,span,cardFactors_mul
    (Nat.pos_of_mem_divisors hc).ne' (Nat.pos_of_mem_divisors hd).ne']
  ring

theorem slot_low (h : Cut v P U) (hm : 2*cardFactors v < step n)
    (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) : cardFactors c + slot n P d < span n P := by
  have ht := omega_le (h.member hd hc)
  rw [cardFactors_mul (Nat.pos_of_mem_divisors hc).ne' (Nat.pos_of_mem_divisors hd).ne'] at ht
  have hi := Nat.mul_le_mul_left (step n) (index_lt hd)
  rw [Nat.mul_succ] at hi
  unfold slot span
  omega

theorem slot_parts (h : Cut v P U) (hm : 2*cardFactors v < step n)
    (hd : d ∈ P.divisors) (hc : c ∈ U.divisors) :
    slot n v (c*d) / span n P = index (axes U) c ∧
    slot n v (c*d) % span n P = cardFactors c + slot n P d := by
  rw [h.slot_split n hd hc]
  exact BSV2.Dyadic.qr (h.slot_low hm hd hc)

theorem row_sum (h : Cut v P U) (hm : 2*cardFactors v < step n)
    (f : ℕ → ZMod b) (i : ℕ) :
    row n v P f i = ∑ c ∈ U.divisors, if index (axes U) c = i then
      prefixWord n P c f * base n ^ cardFactors c else 0 := by
  rw [row,Radix.chunk,Radix.sparse,h.sum]
  refine sum_congr rfl fun c hc => ?_
  by_cases he : index (axes U) c = i
  · rw [ite_eq_left he,prefixWord,Radix.sparse,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨h₁,h₂⟩ := h.slot_parts hm hd hc
    rw [h₁,h₂,ite_eq_left he,weights,pow_add]
    ring
  · rw [ite_eq_right he]
    refine sum_eq_zero fun d hd => ?_
    rw [(h.slot_parts hm hd hc).1,ite_eq_right he,Nat.zero_mul]

theorem row_at (h : Cut v P U) (hm : 2*cardFactors v < step n)
    (f : ℕ → ZMod b) (hc : c ∈ U.divisors) :
    row n v P f (index (axes U) c) = prefixWord n P c f * base n ^ cardFactors c := by
  rw [h.row_sum hm,sum_eq_single_of_mem c hc,ite_eq_left rfl]
  exact fun a ha hne => ite_eq_right (fun he => hne (index_injective ha hc he))

theorem row_zero (h : Cut v P U) (hm : 2*cardFactors v < step n)
    (f : ℕ → ZMod b) (hi : tau U ≤ i) : row n v P f i = 0 := by
  rw [h.row_sum hm]
  exact sum_eq_zero fun c hc => ite_eq_right ((index_lt hc).trans_le hi).ne

end Cut
end BSV2.Bundle
