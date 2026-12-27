import BSV2.AppendixFast

/-!
A Cartesian product of two column matrices costs the sum of their axis
counts. The normalization handles the zero-dimensional and empty cases.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K X Y Z W : Type} [CommRing K] {l v u c d : ℕ}

theorem volume_bound {a C T f : ℕ} (ha : a ≤ u) (hl : 0 < l) :
    a^f * (c*(v^f/l^f)*T + C*v^f) ≤
      c*((u*v)^f/l^f)*T + C*(u*v)^f := by
  have h1 : a^f * (v^f/l^f) ≤ (u*v)^f/l^f := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos hl),mul_assoc,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.div_mul_le_self ..)
  rw [mul_add,← mul_assoc (a^f),mul_left_comm (a^f) c,mul_left_comm (a^f) C]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
    (Nat.mul_le_mul_left _ (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)))

namespace Fast
variable [NeZero l] {F : Phase K l} [Fintype X] [Fintype Y]

theorem repeat_right [DecidableEq Y] {A : Matrix Z X K} (h : Fast F v c A)
    (hy : Fintype.card Y ≤ u) :
    Fast F (u*v) c (cartesian (1 : Matrix Y Y K) A) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun f T ht => ?_⟩
  rw [power_cartesian,power_one]
  have hi := Feasible.replicate (J:=Columns f Y) (h f T ht)
  rw [Fintype.card_pi_const] at hi
  refine ((((hi.input (colPair Y X f).symm).post (colPair Y Z f))).congr ?_).mono
    (volume_bound hy F.pos)
  intro x y
  rw [submatrix_mulVec_equiv,Function.comp_apply,cartesian_identity]

theorem repeat_left [DecidableEq Y] {A : Matrix Z X K} (h : Fast F v c A)
    (hy : Fintype.card Y ≤ u) :
    Fast F (v*u) c (cartesian A (1 : Matrix Y Y K)) := by
  have ht := (h.repeat_right hy).reindex (Equiv.prodComm Z Y) (Equiv.prodComm X Y)
  rw [mul_comm v u]
  have he : (cartesian (1 : Matrix Y Y K) A).submatrix (Equiv.prodComm Z Y) (Equiv.prodComm X Y)
      = cartesian A (1 : Matrix Y Y K) := by
    ext z x
    exact mul_comm .. 
  rwa [he] at ht

theorem product {A : Matrix Z X K} {B : Matrix W Y K}
    [Fintype W] [DecidableEq X] [DecidableEq W]
    (ha : Fast F v c A) (hb : Fast F u d B)
    (hx : Fintype.card X ≤ v) (hw : Fintype.card W ≤ u) :
    Fast F (v*u) (c+d) (cartesian A B) := by
  have h := (ha.repeat_left hw).mul (hb.repeat_right hx)
  rwa [cartesian_mul,Matrix.mul_one,Matrix.one_mul] at h

end Fast

variable [NeZero l]

def digitMatrix (F : Phase K l) : Matrix (ZMod l) (ZMod l) K :=
  Matrix.of fun i j => χ F (i*j)

theorem digitMatrix_run (F : Phase K l) (f : ℕ) :
    (power (digitMatrix F) f).mulVec = dft (I:=Fin f) F := by
  funext x y
  simp only [power_entry,digitMatrix,of_apply,dft,dot,χ_sum]

theorem fast_digit (F : Phase K l) : Fast F l 1 (digitMatrix F) := by
  refine ⟨0,fun f T ht => ?_⟩
  rw [digitMatrix_run,Nat.div_self (pow_pos F.pos _),one_mul,one_mul,zero_mul,add_zero]
  exact ht

end BSV2.Appendix
