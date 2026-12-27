import BSV2.RadixTrim

/-! A uniform bound on the sum of digit weights rules out carries,
including in overlapping sums of polynomial products. -/
namespace BSV2.Radix
open Finset
variable {ι : Type*} {R A W x j i : ℕ} {s : Finset ι} {w f e : ι → ℕ}

theorem digit_sum (hR : 2*A ≤ R) (hw : ∑ t ∈ s, w t < A)
    (hf : ∀ t ∈ s, ∀ j, atDigit R (f t) j ≤ w t) (i : ℕ) :
    atDigit R (∑ t ∈ s, f t) i = ∑ t ∈ s, atDigit R (f t) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [digit_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha] at hw
    have hf' : ∀ t ∈ s, ∀ j, atDigit R (f t) j ≤ w t :=
      fun t ht => hf t (mem_insert_of_mem ht)
    have he := ih (by omega) hf'
    have hu : Small A R (f a) := fun k =>
      (hf a (mem_insert_self ..) k).trans_lt (by omega)
    have hv : Small A R (∑ t ∈ s, f t) := by
      intro k
      rw [he]
      exact (sum_le_sum (fun t ht => hf' t ht k)).trans_lt (by omega)
    rw [sum_insert ha,sum_insert ha,hu.sum hv hR,he]

theorem mono_digit (hx : x < R) (j i : ℕ) :
    atDigit R (x*R^j) i = if j=i then x else 0 := by
  have hr := Nat.zero_lt_of_lt hx
  rcases lt_trichotomy i j with hi|rfl|hi
  · rw [at_mul_low x hi,ite_eq_right hi.ne']
  · rw [at_mul x hr le_rfl,Nat.sub_self,at_zero,Nat.mod_eq_of_lt hx,ite_eq_left rfl]
  · rw [at_mul x hr hi.le,ite_eq_right hi.ne]
    exact digit_out (j:=1) (by rwa [pow_one]) hr (by omega)

def sparse (R : ℕ) (s : Finset ι) (w e : ι → ℕ) := ∑ t ∈ s, w t*R^(e t)

theorem sparse_digit (hR : 2*A ≤ R) (hw : ∑ t ∈ s, w t < A) (e : ι → ℕ) (i : ℕ) :
    atDigit R (sparse R s w e) i = ∑ t ∈ s, if e t=i then w t else 0 := by
  have hw' (t : ι) (ht : t ∈ s) : w t < R := by
    have he := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) ht
    omega
  unfold sparse
  rw [digit_sum hR hw]
  · exact sum_congr rfl fun t ht => mono_digit (hw' t ht) (e t) i
  · intro t ht j
    rw [mono_digit (hw' t ht)]
    split <;> omega

theorem sparse_lt (hW : 0<W) (hr : 0<R) (hw : ∑ t ∈ s, w t < R)
    (he : ∀ t ∈ s, e t < W) : sparse R s w e < R^W := by
  calc
    _ ≤ ∑ t ∈ s, w t * R^(W-1) :=
      sum_le_sum fun t ht => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr
        (by have := he t ht; omega))
    _ = (∑ t ∈ s, w t) * R^(W-1) := (sum_mul ..).symm
    _ < R * R^(W-1) := Nat.mul_lt_mul_of_pos_right hw (pow_pos hr _)
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hW]

theorem sparse_mul {κ : Type*} (R : ℕ) (s : Finset ι) (t : Finset κ)
    (w e : ι → ℕ) (v d : κ → ℕ) :
    sparse R s w e * sparse R t v d =
      sparse R (s ×ˢ t) (fun p => w p.1 * v p.2) (fun p => e p.1 + d p.2) := by
  rw [sparse,sparse,sparse,sum_mul_sum,sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_add]
  ring

end BSV2.Radix
