import BSV2.LunaMovesNetSlice

/-! Expanded vector action of the synchronized contiguous slice. -/
namespace BSV2.Tensor.VDense

open SparseCount
variable {G d U b : ℕ} {I : Fin G → Type} {J : Finset (Fin G)}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E] [Algebra (ZMod b) E]

noncomputable section

theorem synchronized_slice_action (e : Fin d ≃ ↥J) (B : PowerVec (ZMod b) E U)
    (ps : List (Piece I E)) (start len : ℕ) (h : start+len ≤ ps.length)
    (rev : Bool) (v : Selected I J × Fin U → ZMod b) (x : Selected I J × Fin U) :
    (orient rev
      (B.expandMatrix (product (chain (Sync.synchronize
        (fun i a => Sync.pieceSchedule ps (e i).val (start+a)) len))))).mulVec
        (fun z => v ((orderedCellEquiv e U).symm z)) (orderedCellEquiv e U x) =
      (orient rev (B.expandMatrix (selectedProduct J (chain ((ps.drop start).take len))))).mulVec v x := by
  rw [Sync.synchronized_piece_slice ps e start len h]
  exact ordered_slice_action e B ps start len rev v x

end
end BSV2.Tensor.VDense
