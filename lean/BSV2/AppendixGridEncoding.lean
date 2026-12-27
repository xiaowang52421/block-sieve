import BSV2.AppendixGridRadix

/-! Computable mixed-radix coding and upper bounds for the divisors.
No ordering of a noncomputably chosen finite equivalence is assumed.
The caller supplies the single-axis letter encodings. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open Finset
variable {G n r : ℕ} {a x y : Fin G → ℕ}

abbrev Shape (a : Fin G → ℕ) := ∀ i, Fin (a i)

theorem active (h : 0 < ∏ i, a i) (i : Fin G) : 0 < a i :=
  Nat.pos_of_ne_zero fun e => (Nat.ne_of_gt h) (prod_eq_zero (mem_univ i) e)

theorem weight_eq (a : Fin G → ℕ) (i : Fin G) :
    weight a i = ∏ j, if j < i then a j else 1 := by
  induction G with
  | zero => exact Fin.elim0 i
  | succ G ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [weight_zero]
    · rw [weight_succ,ih,Fin.prod_univ_succ]
      simp [Fin.tail]

theorem weight_pos (h : 0 < ∏ i, a i) (i : Fin G) : 0 < weight a i := by
  rw [weight_eq,← prod_filter]
  exact prod_pos fun j _ => active h j

theorem weight_le (h : 0 < ∏ i, a i) (i : Fin G) :
    weight a i * a i ≤ ∏ j, a j := by
  induction G with
  | zero => exact Fin.elim0 i
  | succ G ih =>
    have h₁ := active h
    rw [Fin.prod_univ_succ] at h ⊢
    have ht : 0 < ∏ j, Fin.tail a j := prod_pos fun j _ => h₁ j.succ
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [weight_zero,Nat.one_mul]
      exact Nat.le_mul_of_pos_right _ ht
    · rw [weight_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (ih ht i)

def pack (a : Fin G → ℕ) (x : Shape a) : Fin (∏ i, a i) :=
  ⟨number a (fun i => (x i).val),number_lt (fun i => (x i).isLt)⟩

def unpack (a : Fin G → ℕ) (u : Fin (∏ i, a i)) : Shape a :=
  fun i => ⟨digit a u.val i,Nat.mod_lt _ (active (Nat.zero_lt_of_lt u.isLt) i)⟩

theorem unpack_pack (a : Fin G → ℕ) : Function.LeftInverse (unpack a) (pack a) := by
  intro x
  exact funext fun i => Fin.ext (digit_number (fun j => (x j).isLt) i)

theorem pack_surjective (a : Fin G → ℕ) : Function.Surjective (pack a) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(unpack_pack a).injective,by simp only [Shape,Fintype.card_pi,Fintype.card_fin]⟩).2

def equiv (a : Fin G → ℕ) : Shape a ≃ Fin (∏ i, a i) :=
  ⟨pack a,unpack a,unpack_pack a,
    (unpack_pack a).rightInverse_of_surjective (pack_surjective a)⟩

open SparseCount
variable {I : Fin G → Type} [∀ i, Fintype (I i)]

abbrev sizes (I : Fin G → Type) [∀ i, Fintype (I i)] := fun i => Fintype.card (I i)

abbrev Letters (I : Fin G → Type) [∀ i, Fintype (I i)] := ∀ i, I i ≃ Fin (sizes I i)

theorem size_eq (I : Fin G → Type) [∀ i, Fintype (I i)] :
    (∏ i, sizes I i) = Fintype.card (Address I) := Fintype.card_pi.symm

def code (C : Letters I) : Address I ≃ Fin (Fintype.card (Address I)) :=
  ((Equiv.piCongrRight C).trans (equiv (sizes I))).trans (finCongr (size_eq I))

theorem code_val (C : Letters I) (u : Address I) :
    (code C u).val = number (sizes I) (fun i => (C i (u i)).val) := rfl

theorem code_digit (C : Letters I) (u : Address I) (i : Fin G) :
    digit (sizes I) (code C u).val i = (C i (u i)).val :=
  digit_number (fun j => (C j (u j)).isLt) i

end BSV2.Appendix.Gen.Emit.Radix
