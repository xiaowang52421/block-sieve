import BSV2.LunaScaleVDenseOrder

/-! Reindex expanded matrix entries and actions, including reversed slices. -/
namespace BSV2.Tensor.VDense

open Finset SparseCount
variable {G d U b : ℕ} {I : Fin G → Type} {J : Finset (Fin G)}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E] [Algebra (ZMod b) E]

noncomputable section

def orderedCellEquiv (e : Fin d ≃ ↥J) (U : ℕ) :
    Selected I J × Fin U ≃ Address (orderedAxes I e) × Fin U :=
  (orderedEquiv e).prodCongr (Equiv.refl _)

theorem ordered_expand_entry (e : Fin d ≃ ↥J) (B : PowerVec (ZMod b) E U)
    (ps : List (Piece I E)) (x y : Selected I J × Fin U) :
    B.expandMatrix (product (chain (ps.map (orderedPiece e))))
        (orderedCellEquiv e U x) (orderedCellEquiv e U y) =
      B.expandMatrix (selectedProduct J (chain ps)) x y := by
  change B.rho (product (chain (ps.map (orderedPiece e))) (orderedEquiv e x.1)
    (orderedEquiv e y.1)) x.2 y.2 = B.rho (selectedProduct J (chain ps) x.1 y.1) x.2 y.2
  rw [ordered_chain_entry]

theorem ordered_oriented_entry (e : Fin d ≃ ↥J) (B : PowerVec (ZMod b) E U)
    (ps : List (Piece I E)) (rev : Bool) (x y : Selected I J × Fin U) :
    orient rev (B.expandMatrix (product (chain (ps.map (orderedPiece e)))))
        (orderedCellEquiv e U x) (orderedCellEquiv e U y) =
      orient rev (B.expandMatrix (selectedProduct J (chain ps))) x y := by
  cases rev
  · exact ordered_expand_entry e B ps x y
  · exact ordered_expand_entry e B ps y x

theorem ordered_slice_entry (e : Fin d ≃ ↥J) (B : PowerVec (ZMod b) E U)
    (ps : List (Piece I E)) (start len : ℕ) (rev : Bool) (x y : Selected I J × Fin U) :
    orient rev
      (B.expandMatrix (product (chain (((ps.drop start).take len).map (orderedPiece e)))))
        (orderedCellEquiv e U x) (orderedCellEquiv e U y) =
      orient rev (B.expandMatrix (selectedProduct J (chain ((ps.drop start).take len)))) x y :=
  ordered_oriented_entry e B ((ps.drop start).take len) rev x y

private theorem reindex_action {A C R : Type} [Fintype A] [Fintype C] [CommSemiring R]
    (e : A ≃ C) (M : Matrix A A R) (N : Matrix C C R)
    (h : ∀ x y, N (e x) (e y) = M x y) (v : A → R) (x : A) :
    N.mulVec (fun z => v (e.symm z)) (e x) = M.mulVec v x := by
  change (∑ z, N (e x) z * v (e.symm z)) = ∑ y, M x y * v y
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply,h]

theorem ordered_slice_action (e : Fin d ≃ ↥J) (B : PowerVec (ZMod b) E U)
    (ps : List (Piece I E)) (start len : ℕ) (rev : Bool)
    (v : Selected I J × Fin U → ZMod b) (x : Selected I J × Fin U) :
    (orient rev
      (B.expandMatrix (product (chain (((ps.drop start).take len).map (orderedPiece e)))))).mulVec
        (fun z => v ((orderedCellEquiv e U).symm z)) (orderedCellEquiv e U x) =
      (orient rev (B.expandMatrix (selectedProduct J (chain ((ps.drop start).take len))))).mulVec v x :=
  reindex_action (orderedCellEquiv e U) _ _
    (ordered_slice_entry e B ps start len rev) v x

end
end BSV2.Tensor.VDense
