import BSV2.LunaEdgesPolyGenBounds

/-! The degree-zero monic divisor is one. -/
namespace BSV2.Poly.Fixed
open Polynomial
variable {R : Type} [CommRing R] {F : Polynomial R} {u : ℕ}

theorem monic_constant (hm : F.Monic) (hd : F.natDegree=0) : F=1 := by
  have hc : F.coeff 0=1 := by rw [← hd]; exact hm.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero hd,hc,C_1]

theorem monic_constant_cost (hm : F.Monic) (hd : F.natDegree=0) :
    Feasible (Poly.quotient (u:=u) F) 0 ∧ Feasible (Poly.remainder (u:=u) F) 0 := by
  have he := monic_constant hm hd
  have hq : Poly.quotient (u:=u) F = id := by
    funext x
    simp only [he,Poly.quotient,divByMonic_one,Poly.vector_poly,id_eq]
  have hr : Poly.remainder (u:=u) F = fun _ _ => 0 := by
    funext x i
    simp only [he,Poly.remainder,modByMonic_one,Poly.vector,coeff_zero]
  rw [hq,hr]
  exact ⟨Feasible.permute id,Feasible.zero⟩

end BSV2.Poly.Fixed
