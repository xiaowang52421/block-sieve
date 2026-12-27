import BSV2.AppendixProductLift

/-! Padding a monic polynomial at the low end preserves its reverse. -/
namespace BSV2.Appendix.Product.Machine
open Polynomial
variable {R : Type} [CommRing R] {F : R[X]} {d u i : ℕ}

noncomputable def shiftMonic (u d : ℕ) (F : R[X]) : R[X] := X^(u-d)*F

theorem shiftMonic_monic (hm : F.Monic) : (shiftMonic u d F).Monic :=
  (monic_X.pow _).mul hm

theorem shiftMonic_degree [Nontrivial R] (hm : F.Monic) (hd : F.natDegree=d)
    (h : d≤u) : (shiftMonic u d F).natDegree=u := by
  unfold shiftMonic
  rw [(monic_X.pow _).natDegree_mul hm,natDegree_X_pow,hd]
  omega

theorem shiftMonic_reverse : (shiftMonic u d F).reverse=F.reverse := by
  exact reverse_X_pow_mul F _

theorem shiftMonic_reciprocal : Poly.reciprocal (shiftMonic u d F)=Poly.reciprocal F := by
  unfold Poly.reciprocal
  rw [shiftMonic_reverse]

theorem shiftMonic_coeff : (shiftMonic u d F).coeff i =
    if i < u-d then 0 else F.coeff (i-(u-d)) := by
  rw [shiftMonic,coeff_X_pow_mul']
  split <;> rename_i h
  · simp [show ¬i<u-d by omega]
  · simp [show i<u-d by omega]

end BSV2.Appendix.Product.Machine


