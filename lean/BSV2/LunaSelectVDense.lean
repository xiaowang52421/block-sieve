import BSV2.LunaEdgesPolyGenBounds
import BSV2.Reduction
import BSV2.AppendixProductRelation

/-! Compose multiplication by a fixed power-basis representative with monic reduction. -/
namespace BSV2.Poly.Dense

open Polynomial
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {e : ℕ}

def compose (L₁ : (Fin e → R) → Fin (2*(2*e)) → R)
    (L₂ : (Fin (2*e) → R) → Fin (2*e) → R)
    (x : Fin e → R) (i : Fin e) :=
  L₂ (fun j => L₁ x ⟨j.val,by omega⟩) ⟨i.val,by omega⟩

theorem compose_feasible {L₁ : (Fin e → R) → Fin (2*(2*e)) → R}
    {L₂ : (Fin (2*e) → R) → Fin (2*e) → R} {k₁ k₂ : ℕ}
    (h₁ : Feasible L₁ k₁) (h₂ : Feasible L₂ k₂) :
    Feasible (compose L₁ L₂) (k₁+k₂) :=
  ((h₁.post (fun j : Fin (2*e) => (⟨j.val,by omega⟩ : Fin (2*(2*e))))).seq h₂).post
    (fun i : Fin e => (⟨i.val,by omega⟩ : Fin (2*e)))

noncomputable def multiplyTable (a : Fin e → R) (x : Fin e → R) :=
  linearProduct (2*e) (wires (BSV2.Poly.Fixed.pad e (2*e)) a) (wires (BSV2.Poly.Fixed.pad e (2*e)) x)

theorem polynomial_low (he : 0 < e) (a x : Fin e → R) :
    polynomial (fun j : Fin (2*e) => multiplyTable a x ⟨j.val,by omega⟩) =
      polynomial a * polynomial x := by
  have ha : vector (2*e) (polynomial a) = wires (BSV2.Poly.Fixed.pad e (2*e)) a := by
    rw [← BSV2.Poly.Fixed.polynomial_pad (by omega : e ≤ 2*e) a,vector_poly]
  have hx : vector (2*e) (polynomial x) = wires (BSV2.Poly.Fixed.pad e (2*e)) x := by
    rw [← BSV2.Poly.Fixed.polynomial_pad (by omega : e ≤ 2*e) x,vector_poly]
  have hd : (polynomial a * polynomial x).natDegree < 2*e := by
    have h₁ := poly_natural a he
    have h₂ := poly_natural x he
    exact (natDegree_mul_le).trans_lt (by omega)
  rw [← poly_vector hd]
  congr 1
  funext j
  rw [vector,multiplyTable,multiply_low,ha,hx]

theorem compose_eq [Nontrivial R] (B : PowerVec R E e) (he : 0 < e)
    {Q : Polynomial R} (hQ : B.relation = Q) (a : E)
    {L₁ : (Fin e → R) → Fin (2*(2*e)) → R}
    {L₂ : (Fin (2*e) → R) → Fin (2*e) → R}
    (h₁ : ∀ x, L₁ x = multiplyTable (B.encode a) x)
    (h₂ : L₂ = remainder Q) (x : Fin e → R) :
    compose L₁ L₂ x = B.encode (a * B.decode x) := by
  let z : Fin (2*e) → R := fun j => L₁ x ⟨j.val,by omega⟩
  have hz : polynomial z = polynomial (B.encode a) * polynomial x := by
    simpa only [z,h₁] using polynomial_low he (B.encode a) x
  have hv : B.evaluate z = B.encode (a * B.decode x) := by
    unfold PowerVec.evaluate
    rw [hz,map_mul,B.polynomial_decode he,B.decode_encode,B.polynomial_decode he]
  funext i
  change L₂ z ⟨i.val,by omega⟩ = _
  rw [h₂,← hQ]
  exact (congrFun (B.remainder_evaluates he (by omega : e < 2*e) z) i).symm.trans
    (congrFun hv i)

theorem root_compose_eq [Nontrivial R] {Q : Polynomial R}
    (hQ : Q.Monic) (he : 0 < Q.natDegree) (a : AdjoinRoot Q)
    {L₁ : (Fin Q.natDegree → R) → Fin (2*(2*Q.natDegree)) → R}
    {L₂ : (Fin (2*Q.natDegree) → R) → Fin (2*Q.natDegree) → R}
    (h₁ : ∀ x, L₁ x = multiplyTable ((PowerVec.ofBasis (AdjoinRoot.powerBasis' hQ)).encode a) x)
    (h₂ : L₂ = remainder Q) (x : Fin Q.natDegree → R) :
    compose L₁ L₂ x = (PowerVec.ofBasis (AdjoinRoot.powerBasis' hQ)).encode
      (a * (PowerVec.ofBasis (AdjoinRoot.powerBasis' hQ)).decode x) :=
  compose_eq _ he (Appendix.Product.Monic.basis_relation hQ he) a h₁ h₂ x

end BSV2.Poly.Dense



