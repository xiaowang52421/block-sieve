import BSV2.AppendixGridBlocks

/-! Both matrix directions after restriction of scalars, with all
coordinates kept as separate rows of packed data. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable (Q : Pairs I) (z : Tags Q)
variable [∀ i, Fintype (I i)]
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  (A : PowerVec (ZMod b) E e)

theorem lower_eq (x : Coding.Cell I e → V b L)
    (y : Bits Q z) (j : Fin e) (l : Fin L) :
    answer Q z true (fun a => x (a,j)) y l =
      (A.expandMatrix (product (pairFamily Q))).transpose.mulVec
        (fun a => x a l) (SparseCount.decode Q z y,j) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,← Equiv.sum_comp (cubes Q).symm,
    Fintype.sum_sigma]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · apply sum_congr rfl
    intro v _
    change (if (∀ i, v i ≤ y i) then x (SparseCount.decode Q z v,j) l else 0) =
      ∑ h, A.rho (product (pairFamily Q) (SparseCount.decode Q z v)
        (SparseCount.decode Q z y)) h j * x (SparseCount.decode Q z v,h) l
    rw [cube_same]
    split <;> simp [PowerVec.rho_one,PowerVec.rho_zero]
  · intro w _ hw
    apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro h _
    change A.rho (product (pairFamily Q) (SparseCount.decode Q w v)
      (SparseCount.decode Q z y)) h j * _ = 0
    rw [cube_other Q w (Ne.symm hw),PowerVec.rho_zero,zero_mul]

def matrix (p : Bool) :=
  if p then (A.expandMatrix (product (pairFamily Q))).transpose
  else A.expandMatrix (product (pairFamily Q))

def action (p : Bool) (x : Coding.Cell I e → V b L) (i : Coding.Cell I e) : V b L :=
  fun l => (matrix Q A p).mulVec (fun a => x a l) i

theorem face_action (p : Bool) (x : Coding.Cell I e → V b L) (j : Fin e) :
    Bank.turn p (face Q z (fun a => x (a,j))) =
      face Q z (fun a => action Q A p x (a,j)) := by
  funext i l
  obtain ⟨y,rfl⟩ := (positions Q z).surjective i
  rw [turn_face,face,Equiv.symm_apply_apply]
  cases p with
  | false => exact upper_eq Q z A x y j l
  | true => exact lower_eq Q z A x y j l

end BSV2.Appendix.Gen.Emit.Grid
