import BSV2.Monic

namespace BSV2.PowerVec
open Polynomial Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E] {u c g : ℕ}
variable (B : PowerVec R E c)

noncomputable def relation := X^c - Poly.polynomial (B.encode (B.T^c))

theorem relation_monic [Nontrivial R] (hc : 0 < c) :
    B.relation.Monic ∧ B.relation.natDegree = c := by
  let P := Poly.polynomial (B.encode (B.T^c))
  have hl : (-P).natDegree < (X^c:R[X]).natDegree := by
    rw [natDegree_neg,natDegree_X_pow]
    exact Poly.poly_natural _ hc
  unfold relation
  rw [sub_eq_add_neg]
  exact ⟨(monic_X_pow _).add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans (natDegree_X_pow _)⟩

theorem polynomial_decode (hc : 0 < c) (x : Fin c → R) :
    aeval B.T (Poly.polynomial x) = B.decode x := by
  rw [Poly.evaluate (Poly.poly_natural x hc), Poly.vector_poly]
  rfl

theorem relation_vanish (hc : 0 < c) : aeval B.T B.relation = 0 := by
  rw [relation, map_sub, map_pow, aeval_X,B.polynomial_decode hc,B.decode_encode,sub_self]

noncomputable def evaluate (x : Fin u → R) :=
  B.encode (aeval B.T (Poly.polynomial x))

theorem evaluate_sum (hu : 0 < u) (x : Fin u → R) :
    B.evaluate x = B.encode (∑ i : Fin u, algebraMap R E (x i) * B.T^i.val) := by
  rw [evaluate,Poly.evaluate (Poly.poly_natural _ hu),Poly.vector_poly]

theorem remainder_evaluates [Nontrivial R] (hc : 0 < c) (hu : c < u) (x : Fin u → R) :
    B.evaluate x = fun i : Fin c =>
      Poly.remainder B.relation x ⟨i.val,i.isLt.trans hu⟩ := by
  obtain ⟨hm,hd⟩ := B.relation_monic hc
  have hne : B.relation ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hd
    omega
  let P := Poly.polynomial x %ₘ B.relation
  have hP : P.natDegree < c :=
    (natDegree_modByMonic_lt _ hm hne).trans_eq hd
  have he : aeval B.T P = aeval B.T (Poly.polynomial x) := by
    rw [show P = _ from modByMonic_eq_sub_mul_div _ _,map_sub,map_mul,
      B.relation_vanish hc,zero_mul,sub_zero]
  apply B.decode_injective
  rw [evaluate,decode_encode, ← he,Poly.evaluate hP]
  rfl

theorem general_reduction [Nontrivial R] (hc : 0 < c) (hu : c < u)
    (hg : Bilinear (R:=R) (linearProduct u) g) :
    Feasible (B.evaluate (u:=u)) (2*g+u) := by
  obtain ⟨hm,hd⟩ := B.relation_monic hc
  have he := Poly.remainder_cost hm (by omega) (by omega) hg
  refine (he.post (fun i : Fin c => (⟨i.val,i.isLt.trans hu⟩ : Fin u))).congr ?_
  intro x i
  rw [B.remainder_evaluates hc hu]

theorem multiply_general [Nontrivial R] (hc : 0 < c)
    {g₁ g₂ : ℕ} (h1 : Bilinear (R:=R) (linearProduct c) g₁)
    (h2 : Bilinear (R:=R) (linearProduct (2*c)) g₂) :
    Bilinear B.internalMul (g₁+(2*g₂+2*c)) := by
  refine (h1.post (B.general_reduction hc (by omega) h2)).congr ?_
  intro x y i
  rw [B.evaluate_sum (by omega : 0 < 2*c)]
  exact congrFun (congrArg B.encode (B.internal_eq x y)) i

end BSV2.PowerVec

