import BSV2.AppendixEmbed

/-!
All structural identities can be proved for a single column of digits.
Taking f independent columns preserves matrix products and diagonal phases.
Columnwise routing is represented by the induced maps on functions Fin f → X.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {X Y Z U V K E : Type} [CommRing K] [CommRing E] {l : ℕ}

abbrev Columns (f : ℕ) (X : Type) := Fin f → X

def power (A : Matrix Y X K) (f : ℕ) : Matrix (Columns f Y) (Columns f X) K :=
  Matrix.of fun y x => ∏ i, A (y i) (x i)

theorem power_apply (A : Matrix Y X K) (f : ℕ) (x : Columns f X) (y : Columns f Y) :
    power A f y x = ∏ i, A (y i) (x i) := rfl

theorem power_mul [Fintype Y] (A : Matrix Z Y K) (B : Matrix Y X K) (f : ℕ) :
    power (A*B) f = power A f * power B f := by
  ext z x
  simp only [power_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i y => A (z i) y * B y (x i))]
  exact sum_congr rfl fun y _ => prod_mul_distrib

theorem power_mulVec [Fintype X] [Fintype Y] (A : Matrix Z Y K) (B : Matrix Y X K)
    (f : ℕ) (x : Columns f X → K) :
    (power (A*B) f).mulVec x = (power A f).mulVec ((power B f).mulVec x) := by
  rw [power_mul,mulVec_mulVec]

theorem power_diagonal [DecidableEq X] (d : X → K) (f : ℕ) :
    power (diagonal d) f = diagonal (fun y : Columns f X => ∏ i, d (y i)) := by
  ext y x
  simp only [power_apply,diagonal_apply,prod_ite_zero,mem_univ,forall_const,funext_iff]

theorem power_one (K X : Type) [CommRing K] [DecidableEq X] (f : ℕ) :
    power (1:Matrix X X K) f = 1 := by
  ext y x
  simp only [power_apply,Matrix.one_apply,prod_ite_zero,mem_univ,forall_const,funext_iff,prod_const_one]

theorem power_map (A : Matrix Y X K) (π : K →+* E) (f : ℕ) :
    power (A.map π) f = (power A f).map π := by
  ext y x
  simp only [power_apply,Matrix.map_apply,map_prod]

theorem power_transpose (A : Matrix Y X K) (f : ℕ) :
    power A.transpose f = (power A f).transpose := rfl

def columnsEquiv (e : X ≃ Y) (f : ℕ) : Columns f X ≃ Columns f Y :=
  Equiv.piCongrRight fun _ => e

theorem power_submatrix (A : Matrix Y X K) (r : U ≃ Y) (c : V ≃ X) (f : ℕ) :
    power (A.submatrix r c) f =
      (power A f).submatrix (columnsEquiv r f) (columnsEquiv c f) := rfl

theorem power_entry [Fintype X] (A : Matrix Y X K) (f : ℕ) (y : Columns f Y)
    (x : Columns f X → K) :
    (power A f).mulVec x y = ∑ z, (∏ i, A (y i) (z i)) * x z := rfl

def cartesian (A : Matrix Z X K) (B : Matrix U Y K) : Matrix (Z × U) (X × Y) K :=
  Matrix.of fun o i => A o.1 i.1 * B o.2 i.2

theorem cartesian_mul {W : Type} [Fintype U] [Fintype Y]
    (A : Matrix Z Y K) (B : Matrix W U K) (C : Matrix Y X K) (D : Matrix U V K) :
    cartesian A B * cartesian C D = cartesian (A*C) (B*D) := by
  ext z x
  simp only [Matrix.mul_apply,cartesian,of_apply]
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

def colPair (X Y : Type) (f : ℕ) : Columns f (X × Y) ≃ Columns f X × Columns f Y where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem power_cartesian (A : Matrix Z X K) (B : Matrix U Y K) (f : ℕ) :
    power (cartesian A B) f =
      (cartesian (power A f) (power B f)).submatrix (colPair Z U f) (colPair X Y f) := by
  ext z x
  simp only [power_apply,cartesian,of_apply,submatrix_apply,prod_mul_distrib]
  rfl

theorem cartesian_identity [Fintype X] [Fintype Y] [DecidableEq X] (A : Matrix Z Y K)
    (x : X × Y → K) (q : X × Z) :
    (cartesian (1 : Matrix X X K) A).mulVec x q = A.mulVec (fun y => x (q.1,y)) q.2 := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_eq_single_of_mem q.1 (mem_univ _)]
  · simp only [cartesian,of_apply,Matrix.one_apply,ite_true,one_mul]
    rfl
  · intro y _ hn
    simp [cartesian,Ne.symm hn]

theorem power_character [NeZero l] (F : Phase K l) (a : X → ZMod l) (f : ℕ) (x : Columns f X) :
    (∏ i, χ F (a (x i))) = χ F (∑ i, a (x i)) := (χ_sum ..).symm

end BSV2.Appendix
