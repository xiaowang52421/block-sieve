import BSV2.AppendixProductRemainder

/-! Recognition of the actual monic polynomial of a power basis,
and the finite recurrence used to produce a reciprocal table. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
namespace Monic
variable {F : Polynomial R} {x y z v : Fin u → R}
open Polynomial

theorem relation_eq (B : PowerVec R E u) (hu : 0<u) (hm : F.Monic)
    (hd : F.natDegree=u) (hz : aeval B.T F=0) : B.relation=F := by
  let P : Polynomial R := X^u-F
  have hP : P.natDegree ≤ u-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [show P=(X:Polynomial R)^u-F from rfl,coeff_sub,coeff_X_pow]
    by_cases h : i=u
    · rw [h,← hd,hm.coeff_natDegree,ite_eq_left rfl,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega)]
    simp [h]
  have hp : P.natDegree<u := by omega
  have he : aeval B.T P=B.T^u := by unfold P;rw [map_sub,map_pow,aeval_X,hz,sub_zero]
  have hi : B.decode (Poly.vector u P)=B.T^u := (Poly.evaluate hp B.T).symm.trans he
  have hv : B.encode (B.T^u) = Poly.vector u P := by rw [← hi,B.encode_decode]
  rw [PowerVec.relation,hv,Poly.poly_vector hp]
  unfold P
  abel

theorem basis_relation [Nontrivial R] (hm : F.Monic) (hu : 0<F.natDegree) :
    (PowerVec.ofBasis (AdjoinRoot.powerBasis' hm)).relation=F := by
  refine relation_eq _ hu hm rfl ?_
  change aeval (AdjoinRoot.root F) F=0
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

noncomputable def invCoeff (F : Polynomial R) (i : ℕ) :=
  PowerSeries.coeff i (Poly.reciprocal F)

theorem recurrence (hd : F.natDegree=u) (hi : i<u) :
    invCoeff F i = if i=0 then 1 else
      -(∑ j ∈ range i, F.coeff (u-(j+1))*invCoeff F (i-(j+1))) := by
  rw [invCoeff,Poly.reciprocal_rule]
  by_cases h : i=0
  · simp only [h,ite_true]
  rw [ite_eq_right h,ite_eq_right h,sum_range_succ']
  simp only [Nat.sub_zero,lt_self_iff_false,ite_false,add_zero]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h₁ := mem_range.mp hj
  rw [ite_eq_left (by omega : i-(j+1) < i),coeff_reverse,hd,revAt_le (by omega)]
  rfl


end Monic

end BSV2.Appendix.Product
