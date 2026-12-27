import BSV2.AppendixChirpCost

/-! Coordinate changes and product identities for column matrices. -/
namespace BSV2.Appendix
open Finset Matrix
variable {I J X Y K : Type} [CommRing K] {l : ℕ}

def glue (l : ℕ) (I J : Type) : Vec l I × Vec l J ≃ Vec l (I ⊕ J) :=
  (Equiv.sumArrowEquivProdArrow I J (ZMod l)).symm

def prepend (l : ℕ) (I : Type) : ZMod l × Vec l I ≃ Vec l (Option I) where
  toFun x := fun j => Option.elim j x.1 x.2
  invFun y := (y none,fun i => y (some i))
  left_inv _ := rfl
  right_inv y := by funext i; cases i <;> rfl

theorem dot_glue [Fintype I] [Fintype J] (x y : Vec l I × Vec l J) :
    dot (glue l I J x) (glue l I J y) = dot x.1 y.1 + dot x.2 y.2 := by
  rw [dot,Fintype.sum_sum_type]
  rfl

theorem dot_prepend [Fintype I] (x y : ZMod l × Vec l I) :
    dot (prepend l I x) (prepend l I y) = x.1*y.1 + dot x.2 y.2 := by
  rw [dot,Fintype.sum_option]
  rfl

theorem paired_chars [Fintype I] [NeZero l] (F : Phase K l) :
    paired F I = (chars F (I ⊕ I)).submatrix (glue l I I) (glue l I I) := by
  ext z x
  rw [paired_apply,submatrix_apply,chars,of_apply,dot_glue]

theorem diagonal_reindex [DecidableEq X] [DecidableEq Y] (d : X → K) (s : Y ≃ X) :
    (diagonal d).submatrix s s = diagonal (d ∘ s) := by
  ext y z
  simp only [submatrix_apply,diagonal_apply,Function.comp_apply]
  by_cases h : y=z
  · subst z; simp
  · rw [ite_eq_right (fun he => h (s.injective he)),ite_eq_right h]

theorem Eigen.reindex [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {S Q : Matrix X X K} {a : X → K} (h : Eigen S Q a) (s : Y ≃ X) :
    Eigen (S.submatrix s s) (Q.submatrix s s) (a ∘ s) := by
  rw [Eigen,submatrix_mul_equiv,h,← diagonal_reindex,submatrix_mul_equiv]

theorem Eigen.extend_left [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {S Q : Matrix X X K} {a : X → K} (h : Eigen S Q a) (B : Matrix Y Y K) :
    Eigen (cartesian B S) (cartesian (1 : Matrix Y Y K) Q) (fun z => a z.2) := by
  unfold Eigen
  rw [cartesian_mul,Matrix.mul_one,h]
  ext y x
  rw [diagonal_mul]
  simp only [cartesian,of_apply,diagonal_mul]
  ring

theorem Eigen.identity [Fintype X] [DecidableEq X] (S : Matrix X X K) :
    Eigen S 1 (fun _ => 1) := by
  unfold Eigen
  rw [Matrix.mul_one]
  ext i j
  rw [diagonal_mul,one_mul]

theorem Fast.relab [Fintype X] [Fintype Y] [NeZero l] {F : Phase K l}
    {A : Matrix X X K} {d : ℕ} (h : Fast F (Fintype.card X) d A)
    (s : Y ≃ X) :
    Fast F (Fintype.card Y) d (A.submatrix s s) :=
  (Fintype.card_congr s).symm ▸ (h.reindex s s)

end BSV2.Appendix
