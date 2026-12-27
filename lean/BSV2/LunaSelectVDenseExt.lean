import BSV2.PolyFixedRegular
import BSV2.LunaSelectVDense

/-! Decode a fixed multiplication from its two recorded memory tables. -/
namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2 RAM
variable {b l e : ℕ} [NeZero b] [Nontrivial (ZMod b)]

noncomputable def extMap (b e : ℕ) (w₁ w₂ : Mem) :=
  Poly.Dense.compose
    (fun x => linear b (2*e) w₁ (2*e) (wires (BSV2.Poly.Fixed.pad e (2*e)) x))
    (reduction b (2*e) e w₂)

variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {Q : Polynomial (ZMod b)} {w₁ w₂ : Mem} {z : ZMod b}

theorem extMap_eq (B : PowerVec (ZMod b) E e) (a : E)
    (he : 0 < e) (hQ : Q.Monic) (hd : Q.natDegree = e) (hr : B.relation = Q)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (h₁ : Recorded l z w₁ (2*e) (2*e)
      (wires (BSV2.Poly.Fixed.pad e (2*e)) (B.encode a)))
    (h₂ : Prepared l z (2*e) Q w₂) (x : Fin e → ZMod b) :
    extMap b e w₁ w₂ x = B.encode (a * B.decode x) := by
  have h₂' := (h₂.modulo hl hz hQ (by omega : 0 < Q.natDegree)
    (by omega : Q.natDegree < 2*e)).1
  rw [hd] at h₂'
  unfold extMap
  refine Poly.Dense.compose_eq B he hr a ?_ h₂' x
  intro y
  rw [h₁.compute hl hz]
  rfl

theorem extMap_feasible {v : Fin (2*e) → ZMod b}
    (he : 0 < e) (hQ : Q.Monic) (hd : Q.natDegree = e)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (h₁ : Recorded l z w₁ (2*e) (2*e) v) (h₂ : Prepared l z (2*e) Q w₂) :
    Feasible (extMap b e w₁ w₂) (gateLimit (2*e)+reduceLimit (2*e)) := by
  have h₂' := (h₂.modulo hl hz hQ (by omega : 0 < Q.natDegree)
    (by omega : Q.natDegree < 2*e)).2
  rw [hd] at h₂'
  exact Poly.Dense.compose_feasible
    ((h₁.feasible hl hz).pre (BSV2.Poly.Fixed.pad e (2*e))) h₂'

end BSV2.Appendix.Product.Tape.Fixed
