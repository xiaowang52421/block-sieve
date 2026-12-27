import BSV2.AppendixProductBackward

/-! Split a length 2u vector exactly in half. The retained coefficients
of a product depend only on the shorter input prefixes. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
namespace Monic
variable {F : Polynomial R} {x y z v : Fin u → R}

def fst (i : Fin u) : Fin (2*u) := ⟨i.val,by omega⟩
def snd (i : Fin u) : Fin (2*u) := ⟨u+i.val,by omega⟩
def low (v : Fin (2*u) → R) (i : Fin u) := v (fst i)
def high (v : Fin (2*u) → R) (i : Fin u) := v (snd i)
def join (x y : Fin u → R) (i : Fin (2*u)) :=
  if h : i.val<u then x ⟨i.val,h⟩ else y ⟨i.val-u,by omega⟩

omit [CommRing R] in
theorem low_join (x y : Fin u → R) : low (join x y)=x := by
  funext i
  simp [low,fst,join,i.isLt]

omit [CommRing R] in
theorem high_join (x y : Fin u → R) : high (join x y)=y := by
  funext i
  simp [high,snd,join]

theorem sum_double (f : Fin (2*u) → R) :
    ∑ i, f i = ∑ i : Fin u, f (fst i) + ∑ i : Fin u, f (snd i) := by
  let e : Fin (u+u) ≃ Fin (2*u) := finCongr (two_mul u).symm
  rw [← Equiv.sum_comp e f,Fin.sum_univ_add]
  rfl

theorem pair_double (x y : Fin (2*u) → R) :
    pairing x y = pairing (low x) (low y) + pairing (high x) (high y) :=
  sum_double _

omit [CommRing R] in
theorem high_reverse (x : Fin (2*u) → R) :
    low (Poly.reversed x) = Poly.reversed (high x) := by
  funext i
  unfold Poly.reversed low high fst snd
  dsimp only
  exact congrArg x (Fin.ext (by dsimp only;omega))

def trunc (x y : Fin u → R) := low (linearProduct u x y)
def mirrorMul (x y : Fin u → R) := trunc x (Poly.reversed y)

theorem trunc_low (x y : Fin (2*u) → R) :
    low (trunc x y) = trunc (low x) (low y) := by
  funext i
  unfold trunc low linearProduct
  rw [sum_double]
  have h₁ (j : Fin u) (k : Fin (2*u)) :
      (snd j).val+k.val ≠ (fst (fst i)).val := by
    unfold snd fst;dsimp only;omega
  have h₂ (j : Fin (2*u)) (k : Fin u) :
      j.val+(snd k).val ≠ (fst (fst i)).val := by
    unfold snd fst;dsimp only;omega
  simp only [h₁,ite_false,sum_const_zero,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_double]
  simp only [h₂,ite_false,sum_const_zero,add_zero]
  rfl

theorem mirror_low (x y : Fin (2*u) → R) :
    low (mirrorMul x y) = mirrorMul (low x) (high y) := by
  rw [mirrorMul,trunc_low,high_reverse,mirrorMul]


end Monic

end BSV2.Appendix.Product
