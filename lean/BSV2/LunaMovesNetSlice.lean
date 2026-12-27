import BSV2.LunaScaleVDenseOrderSlices
import BSV2.LunaReachGenericSchedule

/-! Synchronizing a contiguous part of a piece schedule gives its ordered chain. -/
namespace BSV2.Sync

open Tensor SparseCount
variable {G d : ℕ} {I : Fin G → Type} {J : Finset (Fin G)}
  {E : Type} [CommRing E] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

noncomputable section

private theorem run_shift_slice {X : Type} (p : ℕ → Tick E X) (n : ℕ) :
    run p (n+1) = run (fun k => p (k+1)) n ∘ (p 0).act := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, run]
    rfl

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem pieceSchedule_drop (ps : List (Piece I E)) (i : Fin G) (k : ℕ) :
    (fun a => pieceSchedule ps i (k+a)) = pieceSchedule (ps.drop k) i := by
  induction k generalizing ps with
  | zero => simp
  | succ k ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      funext a
      rw [Nat.succ_add]
      change pieceSchedule ps i (k+a) = pieceSchedule (ps.drop k) i a
      exact congrFun (ih ps) a

theorem pieceSchedule_take (ps : List (Piece I E)) (i : Fin G) (n : ℕ)
    (hn : n ≤ ps.length) :
    run (pieceSchedule ps i) n = (chain (ps.take n) i).mulVec := by
  induction n generalizing ps with
  | zero => funext v; simp [run, chain]
  | succ n ih =>
    cases ps with
    | nil => simp at hn
    | cons p ps =>
      rw [run_shift_slice]
      change run (pieceSchedule ps i) n ∘ (pieceTick p i).act = _
      rw [ih ps (by simpa using hn), pieceTick_act]
      funext v
      exact Matrix.mulVec_mulVec v _ _

theorem synchronized_piece_slice (ps : List (Piece I E)) (e : Fin d ≃ ↥J)
    (k n : ℕ) (h : k+n ≤ ps.length) :
    chain (synchronize (fun i a => pieceSchedule ps (e i).val (k+a)) n) =
      chain (((ps.drop k).take n).map (Tensor.VDense.orderedPiece e)) := by
  funext i
  apply Matrix.mulVec_injective
  rw [synchronized_action, Tensor.VDense.ordered_chain]
  change run (fun a => pieceSchedule ps (e i).val (k+a)) n =
    (chain ((ps.drop k).take n) (e i).val).mulVec
  rw [pieceSchedule_drop]
  exact pieceSchedule_take _ _ _ (by simp only [List.length_drop]; omega)

end
end BSV2.Sync
