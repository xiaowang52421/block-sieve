import BSV2.LunaEdgesPolyGenUnit

/-! The two boundary cases of fixed monic division. The quotient and
remainder require only wires and zero outputs in these cases. -/
namespace BSV2.Poly.Fixed
open Polynomial
variable {R : Type} [CommRing R] {F : Polynomial R} {u : ℕ}

theorem dividend_degree_lt [Nontrivial R] (hm : F.Monic) (hu : u≤F.natDegree)
    (hpos : 0<u) (x : Fin u → R) : (Poly.polynomial x).degree < F.degree := by
  rw [degree_eq_natDegree hm.ne_zero]
  exact degree_le_natDegree.trans_lt (by
    exact_mod_cast (Poly.poly_natural x hpos).trans_le hu)

theorem small_quotient [Nontrivial R] (hm : F.Monic) (hu : u≤F.natDegree) :
    Poly.quotient (u:=u) F = fun _ _ => 0 := by
  funext x i
  have hd := dividend_degree_lt hm hu (Nat.zero_lt_of_lt i.isLt) x
  simp only [Poly.quotient,(divByMonic_eq_zero_iff hm).mpr hd,Poly.vector,coeff_zero]

theorem small_remainder [Nontrivial R] (hm : F.Monic) (hu : u≤F.natDegree) :
    Poly.remainder (u:=u) F = id := by
  funext x i
  have hd := dividend_degree_lt hm hu (Nat.zero_lt_of_lt i.isLt) x
  change ((Poly.polynomial x %ₘ F).coeff i.val) = x i
  rw [(modByMonic_eq_self_iff hm).mpr hd]
  exact congrFun (Poly.vector_poly x) i

theorem small_cost [Nontrivial R] (hm : F.Monic) (hu : u≤F.natDegree) :
    Feasible (Poly.quotient (u:=u) F) 0 ∧ Feasible (Poly.remainder (u:=u) F) 0 := by
  rw [small_quotient hm hu,small_remainder hm hu]
  exact ⟨Feasible.zero,Feasible.permute id⟩

theorem constant_quotient (hm : F.Monic) (hd : F.natDegree=0) :
    Poly.quotient (u:=u) F = id := by
  funext x
  simp only [monic_constant hm hd,Poly.quotient,divByMonic_one,Poly.vector_poly,id_eq]

theorem constant_remainder (hm : F.Monic) (hd : F.natDegree=0) :
    Poly.remainder (u:=u) F = fun _ _ => 0 := by
  funext x i
  simp only [monic_constant hm hd,Poly.remainder,modByMonic_one,Poly.vector,coeff_zero]

end BSV2.Poly.Fixed
