import BSV2.LunaScaleVDenseAction

/-! Reindex the selected axes as a smaller finite grid. The whole list,
including the individual pairings and monomials, restricts axis by axis. -/
namespace BSV2.Tensor.VDense
open Finset SparseCount
variable {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E]

noncomputable section
def index (J : Finset (Fin G)) : Fin (Fintype.card ↥J) ≃ ↥J :=
  (Fintype.equivFin ↥J).symm

abbrev axes (I : Fin G → Type) (J : Finset (Fin G)) :=
  fun j : Fin (Fintype.card ↥J) => I ((index J j).val)

def selectedEquiv (J : Finset (Fin G)) : Selected I J ≃ Address (axes I J) :=
  Equiv.piCongrLeft' (fun i : ↥J => I i.val) (Fintype.equivFin ↥J)

def narrowFamily (J : Finset (Fin G)) (M : Family I E) : Family (axes I J) E :=
  fun j => M (index J j).val

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem narrow_product (J : Finset (Fin G)) (M : Family I E) (x y : Selected I J) :
    product (narrowFamily J M) (selectedEquiv J x) (selectedEquiv J y) =
      selectedProduct J M x y := by
  exact (index J).prod_comp (fun i : ↥J => M i.val (x i) (y i))

def narrowPiece (J : Finset (Fin G)) : Piece I E → Piece (axes I J) E
  | .mono P => .mono (fun j => P (index J j).val)
  | .shear P => .shear (fun j => P (index J j).val)

omit [∀ i, Fintype (I i)] in
theorem narrow_factors (J : Finset (Fin G)) (p : Piece I E) :
    factors (narrowPiece J p) = narrowFamily J (factors p) := by
  cases p <;> rfl

theorem narrow_chain (J : Finset (Fin G)) (ps : List (Piece I E)) :
    chain (ps.map (narrowPiece J)) = narrowFamily J (chain ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext j
    change chain (ps.map (narrowPiece J)) j * factors (narrowPiece J p) j =
      chain ps (index J j).val * factors p (index J j).val
    rw [ih,narrow_factors]
    rfl

theorem narrow_chain_entry (J : Finset (Fin G)) (ps : List (Piece I E))
    (x y : Selected I J) :
    product (chain (ps.map (narrowPiece J))) (selectedEquiv J x) (selectedEquiv J y) =
      selectedProduct J (chain ps) x y := by
  rw [narrow_chain]
  exact narrow_product J (chain ps) x y

end
end BSV2.Tensor.VDense
