import BSV2.LunaScaleVDenseProgram
import BSV2.AppendixGridLayout

/-! Reindex a selected tensor grid by a supplied enumeration of its axes. -/
namespace BSV2.Tensor.VDense

open Finset SparseCount
variable {G d : ℕ} {I : Fin G → Type} {J : Finset (Fin G)}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E]

noncomputable section

abbrev orderedAxes (I : Fin G → Type) {J : Finset (Fin G)} (e : Fin d ≃ ↥J) :=
  fun j : Fin d => I (e j).val

def orderedEquiv (e : Fin d ≃ ↥J) : Selected I J ≃ Address (orderedAxes I e) :=
  Equiv.piCongrLeft' (fun i : ↥J => I i.val) e.symm

def orderedFamily (e : Fin d ≃ ↥J) (M : Family I E) : Family (orderedAxes I e) E :=
  fun j => M (e j).val

def orderedPiece (e : Fin d ≃ ↥J) : Piece I E → Piece (orderedAxes I e) E
  | .mono P => .mono (fun j => P (e j).val)
  | .shear P => .shear (fun j => P (e j).val)

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem ordered_product (e : Fin d ≃ ↥J) (M : Family I E) (x y : Selected I J) :
    product (orderedFamily e M) (orderedEquiv e x) (orderedEquiv e y) =
      selectedProduct J M x y := by
  exact e.prod_comp (fun i : ↥J => M i.val (x i) (y i))

omit [∀ i, Fintype (I i)] in
theorem ordered_factors (e : Fin d ≃ ↥J) (p : Piece I E) :
    factors (orderedPiece e p) = orderedFamily e (factors p) := by
  cases p <;> rfl

theorem ordered_chain (e : Fin d ≃ ↥J) (ps : List (Piece I E)) :
    chain (ps.map (orderedPiece e)) = orderedFamily e (chain ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext j
    change chain (ps.map (orderedPiece e)) j * factors (orderedPiece e p) j =
      chain ps (e j).val * factors p (e j).val
    rw [ih, ordered_factors]
    rfl

theorem ordered_chain_entry (e : Fin d ≃ ↥J) (ps : List (Piece I E))
    (x y : Selected I J) :
    product (chain (ps.map (orderedPiece e))) (orderedEquiv e x) (orderedEquiv e y) =
      selectedProduct J (chain ps) x y := by
  rw [ordered_chain]
  exact ordered_product e (chain ps) x y

omit [∀ i, DecidableEq (I i)] in
theorem ordered_total (e : Fin d ≃ ↥J) :
    BSV2.Appendix.Gen.Emit.Grid.total (orderedAxes I e) =
      ∏ i ∈ J, Fintype.card (I i) := by
  classical
  change Fintype.card (Address (orderedAxes I e)) = _
  rw [Fintype.card_pi]
  change (∏ j : Fin d, Fintype.card (I (e j).val)) = _
  rw [e.prod_comp (fun i : ↥J => Fintype.card (I i.val))]
  exact (Finset.prod_subtype J (fun _ => Iff.rfl) (fun i => Fintype.card (I i))).symm

end
end BSV2.Tensor.VDense
