import BSV2.AppendixProductLevelRun

/-! The recursion is level-synchronous. Below the threshold, the
state of the level stays fixed. Thus bits U rounds always suffice
without a control stack or a precomputed sequence of radices. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
open ShortCost
variable {Q U : ℕ}

def size (l U : ℕ) : ℕ → ℕ
  | 0 => U
  | i+1 => let u := size l U i
           if 32 < bits u then degree l u else u

def rows (l Q U : ℕ) : ℕ → ℕ
  | 0 => Q
  | i+1 => let u := size l U i
           if 32 < bits u then rows l Q U i * radix l u else rows l Q U i

def data (l U : ℕ) (X : Grid R) : ℕ → Grid R
  | 0 => X
  | i+1 => let u := size l U i
           if 32 < bits u then enter l u (data l U X i) else data l U X i

theorem bits_le (hu : 0<u) : bits u ≤ u := Nat.log_lt_self _ hu.ne'

theorem bits_clog (hu : 0<u) : bits u=Nat.clog 2 (u+1) := by
  apply le_antisymm
  · exact (Nat.log_lt_iff_lt_pow (by decide : 1<2) hu.ne').mpr (Nat.le_pow_clog (by decide) _)
  · exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (lt_pow_bits u)

theorem small_iff (hu : 0<u) : u<2^32 ↔ bits u≤32 :=
  (Nat.log_lt_iff_lt_pow (by decide : 1<2) hu.ne').symm

theorem size_large (hi : 32 < bits (size l U i)) :
    size l U (i+1)=degree l (size l U i) := by simp only [size,hi,ite_true]
theorem size_small (hi : bits (size l U i)≤32) :
    size l U (i+1)=size l U i := by simp only [size,not_lt.mpr hi,ite_false]
theorem rows_large (Q : ℕ) (hi : 32 < bits (size l U i)) :
    rows l Q U (i+1)=rows l Q U i*radix l (size l U i) := by simp only [rows,hi,ite_true]
theorem rows_small (Q : ℕ) (hi : bits (size l U i)≤32) :
    rows l Q U (i+1)=rows l Q U i := by simp only [rows,not_lt.mpr hi,ite_false]
theorem data_large (X : Grid R) (hi : 32 < bits (size l U i)) :
    data l U X (i+1)=enter l (size l U i) (data l U X i) := by simp only [data,hi,ite_true]
theorem data_small (X : Grid R) (hi : bits (size l U i)≤32) :
    data l U X (i+1)=data l U X i := by simp only [data,not_lt.mpr hi,ite_false]

theorem size_bound (hl : l=2 ∨ l=3) (hU : 0<U) (i : ℕ) :
    0<size l U i ∧ size l U i≤U := by
  induction i with
  | zero => exact ⟨hU,le_rfl⟩
  | succ i ih =>
    by_cases hi : 32 < bits (size l U i)
    · rw [size_large hi]
      exact ⟨degree_pos hl ih.1,(recursive_smaller hl hi).le.trans ih.2⟩
    rw [size_small (le_of_not_gt hi)]
    exact ih

theorem rows_pos (hl : l=2 ∨ l=3) (hQ : 0<Q) (i : ℕ) : 0<rows l Q U i := by
  induction i with
  | zero => exact hQ
  | succ i ih =>
    by_cases hi : 32 < bits (size l U i)
    · rw [rows_large Q hi]
      exact Nat.mul_pos ih (radix_pos hl _)
    rw [rows_small Q (le_of_not_gt hi)]
    exact ih

theorem size_decrease (hl : l=2 ∨ l=3) (U i : ℕ) :
    bits (size l U i)≤32 ∨ bits (size l U i)+i≤bits U := by
  induction i with
  | zero => exact Or.inr le_rfl
  | succ i ih =>
    by_cases hi : 32 < bits (size l U i)
    · rw [size_large hi]
      have := degree_bits hl hi
      omega
    rw [size_small (le_of_not_gt hi)]
    exact Or.inl (le_of_not_gt hi)

theorem terminal (hl : l=2 ∨ l=3) (U : ℕ) :
    bits (size l U (bits U)) ≤ 32 := by have := size_decrease hl U (bits U);omega


end BSV2.Appendix.Product
