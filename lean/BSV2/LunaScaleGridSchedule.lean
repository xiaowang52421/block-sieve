import BSV2.LunaScaleGridTicks

/-! The old and extra axis identities hold at every clock. -/
namespace BSV2.Tensor.Padding
open SparseCount Sync
variable {g G : ℕ} {I : Fin g → Type} {E : Type} [CommRing E]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

omit [∀ i, DecidableEq (I i)] in
theorem schedule_pad_old (ps : List (Piece I E)) (j : Fin G) (h : j.val < g)
    (n : ℕ) (y : Axis I j) :
    let a := pieceSchedule (ps.map (padPiece (G:=G))) j n
    let b := pieceSchedule ps ⟨j.val,h⟩ n
    let f := axisEquiv (I:=I) j h
    a.src y = f.symm (b.src (f y)) ∧
      a.scale y = b.scale (f y) ∧
      a.combine.get y = (b.combine.get (f y)).map f.symm := by
  induction ps generalizing n with
  | nil => simp [pieceSchedule,Tick.idle,Match.idle]
  | cons p ps ih =>
    cases n with
    | zero => exact tick_pad_old p j h y
    | succ n => exact ih n

omit [∀ i, DecidableEq (I i)] in
theorem schedule_pad_new (ps : List (Piece I E)) (j : Fin G) (h : ¬j.val < g) (n : ℕ) :
    pieceSchedule (ps.map (padPiece (G:=G))) j n = Tick.idle E (Axis I j) := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    cases n with
    | zero => exact tick_pad_new p j h
    | succ n => exact ih n

end BSV2.Tensor.Padding
