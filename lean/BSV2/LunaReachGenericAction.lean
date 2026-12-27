import BSV2.LunaReachGenericSchedule

/-! A common clock may be padded with idle ticks. The tensor operator
can be evaluated from the same per-axis runs. -/
namespace BSV2.Sync
open Tensor SparseCount Finset
variable {G : ℕ} {I : Fin G → Type} {E : Type} [CommRing E]

theorem pieceSchedule_idle [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ps : List (Piece I E)) (i : Fin G) {k : ℕ} (hk : ps.length ≤ k) :
    pieceSchedule ps i k = Tick.idle E (I i) := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      change pieceSchedule ps i k = _
      exact ih (by simpa using hk)

theorem pieceSchedule_pad [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ps : List (Piece I E)) (i : Fin G) {d : ℕ} (hd : ps.length ≤ d) :
    run (pieceSchedule ps i) d = (chain ps i).mulVec := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => simpa using pieceSchedule_run ps i
  | succ k ih =>
    rw [show ps.length+(k+1) = (ps.length+k)+1 by omega,run,ih (by omega),
      pieceSchedule_idle ps i (by omega)]
    funext v y
    exact congrFun (Tick.idle_act _) y

theorem pieceSchedule_tensor [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ps : List (Piece I E)) (v : Address I → E) (y : Address I) :
    (product (chain ps)).mulVec v y =
      ∑ x, (∏ i, run (pieceSchedule ps i) ps.length (Pi.single (x i) 1) (y i)) * v x := by
  simp only [Matrix.mulVec,dotProduct,pieceSchedule_product]

end BSV2.Sync
