import BSV2.LunaScaleVDenseMono
import BSV2.LunaScaleVDenseOrder

namespace BSV2.Tensor.VDense

open Finset SparseCount Coding
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G d e k : ℕ} {I : Fin G → Type} {J : Finset (Fin G)}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- A full monomial layer costs the volume times the cost of one scalar. -/
theorem monoPiece_full (B : PowerVec R E e) (P : ∀ i, Mono (I i) E)
    (L : Address I → (Fin e → R) → Fin e → R)
    (hL : ∀ x v, L x v = B.encode ((∏ i, (P i).scale (x i)) * B.decode v))
    (hcost : ∀ x, Feasible (L x) k) :
    Feasible (B.expandMatrix (product (factors (.mono P)))).mulVec
      (Fintype.card (Address I)*k) := by
  have h := monoPiece_selected B P L univ hL (fun x _ => hcost x)
  rw [card_univ] at h
  exact h.congr (fun v x => by simp [selected])

/-- The same bound for the selected axes in any supplied order. -/
theorem ordered_mono_full (e' : Fin d ≃ ↥J) (B : PowerVec R E e)
    (P : ∀ i, Mono (orderedAxes I e' i) E)
    (L : Address (orderedAxes I e') → (Fin e → R) → Fin e → R)
    (hL : ∀ x v, L x v = B.encode ((∏ i, (P i).scale (x i)) * B.decode v))
    (hcost : ∀ x, Feasible (L x) k) :
    Feasible (B.expandMatrix (product (factors (.mono P)))).mulVec
      ((BSV2.Appendix.Gen.Emit.Grid.total (orderedAxes I e'))*k) :=
  monoPiece_full B P L hL hcost

end BSV2.Tensor.VDense
