import BSV2.AppendixProductHankel

/-! The low half of a remainder needs two products of length u,
rather than two products at the original length 2u. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
namespace Monic
variable {F : Polynomial R} {x y z v : Fin u → R}

noncomputable def forward (F : Polynomial R) (u : ℕ) := Poly.vector u F
noncomputable def reciprocal (F : Polynomial R) (u : ℕ) := Poly.part u (Poly.reciprocal F)

theorem low_quotient (hm : F.Monic) (hd : F.natDegree=u) (hu : 0<u)
    (x : Fin (2*u) → R) :
    low (Poly.quotient F x) = Poly.reversed (mirrorMul (reciprocal F u) (high x)) := by
  have he : mirrorMul (reciprocal F u) (high x) =
      low (trunc (reciprocal F (2*u)) (Poly.reversed x)) :=
    (mirror_low (reciprocal F (2*u)) x).symm
  rw [Poly.quotient_vector hm (by omega) (by omega),he]
  funext i
  have hi := i.isLt
  unfold low fst wires Poly.reversePlace Poly.reversed
  dsimp only
  rw [dite_eq_left (show i.val<2*u-F.natDegree by omega),read_some]
  apply congrArg (linearProduct (2*u) _ _)
  exact Fin.ext (by unfold fst;dsimp only;omega)

theorem low_remainder (hm : F.Monic) (hd : F.natDegree=u) (hu : 0<u)
    (x : Fin (2*u) → R) :
    low (Poly.remainder F x) = descend (reciprocal F u) (forward F u) x := by
  have he : low (Poly.remainder F x) =
      low x - low (trunc (forward F (2*u)) (Poly.quotient F x)) := by
    funext i
    exact Poly.remainder_vector F x (fst i)
  rw [he,trunc_low,low_quotient hm hd hu]
  rfl

theorem evaluate_eq [Nontrivial R] (B : PowerVec R E u) (hu : 0<u)
    (x : Fin (2*u) → R) :
    B.evaluate x = descend (reciprocal B.relation u) (forward B.relation u) x := by
  obtain ⟨hm,hd⟩ := B.relation_monic hu
  rw [B.remainder_evaluates hu (by omega),← low_remainder hm hd hu]
  rfl

theorem evaluate_adjoint [Nontrivial R] (B : PowerVec R E u) (hu : 0<u)
    (x : Fin (2*u) → R) (y : Fin u → R) :
    pairing (B.evaluate x) y =
      pairing x (ascend (reciprocal B.relation u) (forward B.relation u) y) := by
  rw [evaluate_eq B hu,adjoint]

theorem scale_eq [Nontrivial R] (B : PowerVec R E u) (hu : 0<u)
    (x y : Fin u → R) :
    descend (reciprocal B.relation u) (forward B.relation u) (linearProduct u x y) =
      B.internalMul x y := by
  rw [← evaluate_eq B hu,B.evaluate_sum (by omega)]
  exact congrArg B.encode (B.internal_eq x y)

theorem scale_pair [Nontrivial R] (B : PowerVec R E u) (hu : 0<u)
    (x y z : Fin u → R) :
    pairing (B.internalMul x y) z =
      pairing y (Product.adjoint x (ascend (reciprocal B.relation u) (forward B.relation u) z)) := by
  rw [← scale_eq B hu,adjoint,adjoint_pair]


end Monic

end BSV2.Appendix.Product
