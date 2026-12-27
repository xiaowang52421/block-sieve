import BSV2.AppendixProductHalves

/-! A truncated Toeplitz product with a reversed operand is a
symmetric Hankel map. Thus the same two products, with exchanged
multipliers, implement the transpose needed by local weighting. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
namespace Monic
variable {F : Polynomial R} {x y z v : Fin u → R}

omit [CommRing R] in
theorem reversed_rev (x : Fin u → R) (i : Fin u) : Poly.reversed x i.rev=x i := by
  unfold Poly.reversed
  exact congrArg x (Fin.ext (by dsimp only;rw [Fin.val_rev];omega))

theorem mirror_entry (x y : Fin u → R) (i : Fin u) :
    mirrorMul x y i = ∑ j : Fin u, ∑ a : Fin u,
      if a.val+u=i.val+j.val+1 then x a*y j else 0 := by
  unfold mirrorMul trunc low linearProduct fst
  rw [sum_comm,← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  simp only [Fin.revPerm_apply,Fin.val_rev,reversed_rev]
  split_ifs <;> first | rfl | omega

theorem mirror_pair (x y z : Fin u → R) :
    pairing (mirrorMul x y) z = pairing y (mirrorMul x z) := by
  simp only [pairing,mirror_entry,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  rw [Nat.add_comm j.val i.val]
  split <;> first | rfl | ac_rfl

def double (x y z : Fin u → R) := mirrorMul y (mirrorMul x z)
def descend (x y : Fin u → R) (v : Fin (2*u) → R) := low v - double x y (high v)
def ascend (x y z : Fin u → R) := join z (-double y x z)

theorem double_pair (x y z v : Fin u → R) :
    pairing (double x y z) v = pairing z (double y x v) := by
  rw [double,mirror_pair,mirror_pair,double]

theorem adjoint (x y z : Fin u → R) (v : Fin (2*u) → R) :
    pairing (descend x y v) z = pairing v (ascend x y z) := by
  rw [ascend,pair_double,low_join,high_join]
  have he : pairing (descend x y v) z =
      pairing (low v) z - pairing (double x y (high v)) z := by
    simp only [pairing,descend,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [he,double_pair]
  simp only [pairing,Pi.neg_apply,mul_neg,sum_neg_distrib,sub_eq_add_neg]


end Monic

end BSV2.Appendix.Product
