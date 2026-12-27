import BSV2.AppendixParallel

/-!
The repair identity can be replicated over arbitrary finite label sets.
Replication multiplies the number of independent rows and check rows by
the same factor and leaves the pencil depth unchanged.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {J D Z E : Type} [CommRing E] {l M s t : ℕ}

def copies (Z : Type) [DecidableEq Z] (A : Matrix D J E) : Matrix (D × Z) (J × Z) E :=
  blockDiagonal fun _ => A

variable [Fintype J] [Fintype Z] [DecidableEq Z]

theorem copies_column (A : Matrix D J E) (x : J × Z → E) (z : Z) :
    column ((copies Z A).mulVec x) z = A.mulVec (column x z) := by
  funext j
  simp only [column,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,copies,
    blockDiagonal_apply,ite_mul,zero_mul,Fintype.sum_ite_eq]

omit [Fintype J] [Fintype Z] in
theorem copies_transpose (A : Matrix D J E) :
    (copies Z A).transpose = copies Z A.transpose := by
  rw [copies,blockDiagonal_transpose]
  rfl

theorem copies_pow [DecidableEq J] (A : Matrix J J E) (t : ℕ) :
    (copies Z A)^t = copies Z (A^t) := by
  rw [copies,← blockDiagonal_pow]
  rfl

variable [NeZero l]

omit [Fintype J] [Fintype Z] in
theorem copies_pencil (F : Phase E l) (A : Input l M → Matrix J J E) (k : Plane l M) :
    matrixPencil F (fun u => copies Z (A u)) k = copies Z (matrixPencil F A k) := by
  ext ⟨j,z⟩ ⟨i,w⟩
  by_cases h : z=w
  · simp only [matrixPencil,of_apply,copies,blockDiagonal_apply,ite_eq_left h,pencil]
  · simp only [matrixPencil,of_apply,copies,blockDiagonal_apply,ite_eq_right h,pencil,
      zero_mul,sum_const_zero]

variable [DecidableEq J] [Fintype D]

def RepairLaw (F : Phase E l) (A : Input l M → Matrix J J E)
    (H : Matrix D J E) (R : Plane l M → Matrix D D E) (t : ℕ) : Prop :=
  ∀ k x, let P := (matrixPencil F A k)^t
         let z := phaseProduct F k
         let y := P.mulVec x
         let a := (R k).mulVec (H.mulVec y - z • H.mulVec x)
         y - P.mulVec (H.transpose.mulVec a) + H.transpose.mulVec (z • a) = z • x

theorem Plan.law {F : Phase E l} (P : Plan F J M s t) :
    RepairLaw F P.mix P.H P.restore t := P.correction

theorem RepairLaw.copies {F : Phase E l} {A : Input l M → Matrix J J E}
    {H : Matrix D J E} {R : Plane l M → Matrix D D E} (h : RepairLaw F A H R t)
    (Z : Type) [DecidableEq Z] [Fintype Z] :
    RepairLaw F (fun u => Appendix.copies Z (A u)) (Appendix.copies Z H)
      (fun k => Appendix.copies Z (R k)) t := by
  intro k x
  dsimp only
  rw [copies_pencil,copies_pow,copies_transpose]
  have hcol : ∀ u v : J × Z → E, (∀ z, column u z = column v z) → u = v :=
    fun _ _ h => funext fun ⟨j,z⟩ => congrFun (h z) j
  apply hcol
  intro z
  have hc : ∀ (U : Type) (v w : U × Z → E), column (v-w) z = column v z - column w z :=
    fun _ _ _ => rfl
  have hd : ∀ (U : Type) (v : U × Z → E) (a : E), column (a • v) z = a • column v z :=
    fun _ _ _ => rfl
  have ha : ∀ (U : Type) (v w : U × Z → E), column (v+w) z = column v z + column w z :=
    fun _ _ _ => rfl
  simp only [ha,hc,hd,copies_column]
  exact h k (column x z)

end BSV2.Appendix
