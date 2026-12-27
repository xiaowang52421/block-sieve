import BSV2.LunaReachGenericSchedule
import BSV2.LunaScaleGenericPiece

/-! The visible list schedule commutes with padding by singleton axes.
This uses only the actual pieces and does not assume a uniform circuit. -/
namespace BSV2.Tensor.Padding
open SparseCount Sync
variable {g G : ℕ} {I : Fin g → Type} {E : Type} [CommRing E]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem synchronize_schedule_chain (ps : List (Piece I E)) :
    chain (synchronize (pieceSchedule ps) ps.length) = chain ps := by
  funext i
  exact Matrix.mulVec_injective
    ((synchronized_action (pieceSchedule ps) ps.length i).trans (pieceSchedule_run ps i))

theorem synchronize_padded_product (hg : g ≤ G) (ps : List (Piece I E))
    (y x : Address (Axis I : Fin G → Type)) :
    product (chain (synchronize (pieceSchedule (ps.map (padPiece (G:=G))))
      (ps.map (padPiece (G:=G))).length)) y x =
      product (chain ps) (lowerPoint hg y) (lowerPoint hg x) := by
  rw [synchronize_schedule_chain,product_chain_pad hg]

end BSV2.Tensor.Padding
