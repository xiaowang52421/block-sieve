import BSV2.AppendixGridOrder

/-!
An explicit position within each retained cube and the exact action
of both directions on the paired tensor. Inactive axes have factor
one; no fictitious bits are introduced.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable (Q : Pairs I) (z : Tags Q)

def digits (x : Bits Q z) : Fin G → ℕ := fun i => (x i).val
def widths : Fin G → ℕ := fun i => (Q i).dim (z i)

def localCode : Bits Q z ≃ Fin (2^dim Q z) :=
  (Radix.equiv (Radix.binary (widths Q z))).trans
    (finCongr (by
      change (∏ i, 2^((Q i).dim (z i))) = _
      rw [prod_pow_eq_pow_sum];rfl))

def positions : Bits Q z ≃ BoolGrid (dim Q z) :=
  (localCode Q z).trans (cubeCode _).symm

theorem position (x : Bits Q z) : cubeCode _ (positions Q z x) = localCode Q z x :=
  Equiv.apply_symm_apply _ _

theorem local_val (x : Bits Q z) :
    (localCode Q z x).val = Radix.number (Radix.binary (widths Q z)) (digits Q z x) := rfl

theorem position_order (x y : Bits Q z) :
    (∀ i, positions Q z x i ≤ positions Q z y i) ↔ ∀ i, x i ≤ y i := by
  have h : Radix.below (dim Q z) (localCode Q z x).val (localCode Q z y).val ↔
      ∀ i, x i ≤ y i :=
    Radix.binary_order (a:=widths Q z) (x:=digits Q z x) (y:=digits Q z y)
      (fun i => (Q i).dim_le (z i)) (fun i => (x i).isLt) (fun i => (y i).isLt)
  rw [Radix.below_coords,← position,← position,Bank.coords_code,Bank.coords_code,
    Bank.swap_order] at h
  exact h

def face (x : Address I → V b L) : BoolGrid (dim Q z) → V b L :=
  fun g => x (SparseCount.decode Q z ((positions Q z).symm g))

def answer (rev : Bool) (x : Address I → V b L) (y : Bits Q z) : V b L :=
  fun l => ∑ a : Bits Q z, if (if rev then ∀ i, a i ≤ y i else ∀ i, y i ≤ a i)
    then x (SparseCount.decode Q z a) l else 0

theorem turn_face (p : Bool) (x : Address I → V b L) (y : Bits Q z) :
    Bank.turn p (face Q z x) (positions Q z y) = answer Q z p x y := by
  funext l
  cases p with
  | false =>
    rw [Bank.positive,Bank.transformed,shearPower,← Equiv.sum_comp (positions Q z)]
    simp only [position_order,answer,face,Equiv.symm_apply_apply,Bool.false_eq_true,ite_false]
  | true =>
    rw [Bank.negative,Bank.lowerShear,← Equiv.sum_comp (positions Q z)]
    simp only [position_order,answer,face,Equiv.symm_apply_apply,ite_true]

variable [∀ i, Fintype (I i)]

theorem upper_eq {E : Type} [CommRing E] [Algebra (ZMod b) E]
    (A : PowerVec (ZMod b) E e) (x : Coding.Cell I e → V b L)
    (y : Bits Q z) (j : Fin e) (l : Fin L) :
    answer Q z false (fun a => x (a,j)) y l =
      (A.expandMatrix (product (pairFamily Q))).mulVec
        (fun a => x a l) (SparseCount.decode Q z y,j) :=
  (cube_expanded Q z A (fun a => x a l) y j).symm

end BSV2.Appendix.Gen.Emit.Grid
