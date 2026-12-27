import BSV2.BundleNode

/-! Two interpretations of a traversal. Input packets add as natural
numbers. Reverse packets account for a separate residue at every t. -/
namespace BSV2.Bundle
open Finset
variable {n v b i c x t : ℕ} {u : Node} {F : ℕ → ZMod b}

def SmallInput (n : ℕ) (F : ℕ → ZMod b) := ∀ k, n.sqrt < k → F k = 0

namespace Node

def forward (n v : ℕ) (F : ℕ → ZMod b) (u : Node) :=
  prefixWord n (part v u.level) u.tail F * base n ^ u.shift

def back (b n v x : ℕ) (u : Node) (t : ℕ) :=
  returns b n (part v u.level) u.tail (x / base n ^ u.shift) t

theorem miss_forward (hf : SmallInput n F) (h : n.sqrt < u.tail) [NeZero b] (v : ℕ) :
    forward n v F u = 0 := by
  unfold forward prefixWord Radix.sparse
  suffices (∑ d ∈ (part v u.level).divisors, (F (u.tail*d)).val *
      base n ^ slot n (part v u.level) d) = 0 by rw [this,Nat.zero_mul]
  apply sum_eq_zero
  intro d hd
  rw [hf _ (h.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hd))),
    ZMod.val_zero,Nat.zero_mul]

theorem miss_back (h : n.sqrt < u.tail) (ht : t ≤ n.sqrt) (b v x : ℕ) :
    back b n v x u t = 0 := by
  unfold back returns
  apply sum_eq_zero
  intro d hd
  have hh := (ht.trans_lt h).trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hd))
  exact ite_eq_right hh.ne'

theorem forward_step (hi : u.level ≤ degree v) (he : 0 < u.level) (n : ℕ)
    (F : ℕ → ZMod b) :
    forward n v F u = ∑ j ∈ range (arity v u), forward n v F (kid false n v u j) := by
  obtain ⟨_|i,c,x⟩ := u
  · exact False.elim (Nat.not_lt_zero _ he)
  have hh : i < degree v := hi
  change prefixWord n (part v (i+1)) c F * base n ^ x = _
  rw [part_step hh,(part_after hh).full,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [forward,kid,Nat.add_sub_cancel,Bool.false_eq_true,ite_false,pow_add]
  ring

theorem back_step (hi : u.level ≤ degree v) (he : 0 < u.level) (b n x t : ℕ) :
    back b n v x u t = ∑ j ∈ range (arity v u), back b n v x (kid true n v u j) t := by
  obtain ⟨_|i,c,y⟩ := u
  · exact False.elim (Nat.not_lt_zero _ he)
  have hh : i < degree v := hi
  change returns b n (part v (i+1)) c (x/base n^y) t = _
  rw [part_step hh,(part_after hh).feed]
  refine sum_congr rfl fun j _ => ?_
  simp only [back,kid,Nat.add_sub_cancel,↓reduceIte,pow_add,Nat.div_div_eq_div_mul]

theorem back_hit (h : Sound n v u) (b x t : ℕ) :
    back b n v x u t = give b n (part v u.level*u.tail) u.level (x/base n^u.shift) t := by
  have hc := (row_cut h.pos u.level).restrict (dvd_refl _) (Nat.dvd_of_mem_divisors h.divides)
  have hp := hc.take
  have hr := hc.drop
  rw [part_degree h.pos h.depth] at hp hr
  rw [back,give,hp,hr]

end Node
end BSV2.Bundle
