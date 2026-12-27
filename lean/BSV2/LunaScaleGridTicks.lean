import BSV2.LunaScaleGridArity
import BSV2.LunaReachGenericSchedule
import BSV2.LunaScaleGenericPiece

/-! Compare the three fields of the padded schedule on old and new axes. -/
namespace BSV2.Tensor.Padding
open SparseCount Sync
variable {g G : ℕ} {I : Fin g → Type} {E : Type} [CommRing E]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem mate_pull {X Y : Type} (e : Y ≃ X) (P : Pairing X) (y : Y) :
    Match.ofPairMate (pullPair e P) y = (Match.ofPairMate P (e y)).map e.symm := by
  classical
  change (if h : digit P (P.split (e y)) = 0 ∧ 1 < 2^(P.dim (P.split (e y)).1) then
      some (e.symm (P.split.symm ⟨(P.split (e y)).1,⟨1,h.2⟩⟩)) else none) =
    (if h : digit P (P.split (e y)) = 0 ∧ 1 < 2^(P.dim (P.split (e y)).1) then
      some (P.split.symm ⟨(P.split (e y)).1,⟨1,h.2⟩⟩) else none).map e.symm
  split <;> simp_all

omit [∀ i, DecidableEq (I i)] in
theorem tick_pad_old (p : Piece I E) (j : Fin G) (h : j.val < g) (y : Axis I j) :
    let a := pieceTick (padPiece (G:=G) p) j
    let b := pieceTick p ⟨j.val,h⟩
    let f := axisEquiv (I:=I) j h
    a.src y = f.symm (b.src (f y)) ∧
      a.scale y = b.scale (f y) ∧
      a.combine.get y = (b.combine.get (f y)).map f.symm := by
  cases p with
  | mono T =>
    simp [padPiece,pieceTick,pullMono,h,Match.idle]
  | shear P =>
    simp only [padPiece,pieceTick,padPairs,h,↓reduceDIte,Equiv.refl_apply,
      Equiv.symm_apply_apply,true_and]
    exact mate_pull (axisEquiv j h) (P ⟨j.val,h⟩) y

omit [∀ i, DecidableEq (I i)] in
theorem tick_pad_new (p : Piece I E) (j : Fin G) (h : ¬j.val < g) :
    pieceTick (padPiece (G:=G) p) j = Tick.idle E (Axis I j) := by
  cases p with
  | mono T =>
    simp [padPiece,pieceTick,h,Mono.idle,Tick.idle]
  | shear P =>
    have hm : Match.fromPair (Pairing.trivial (Axis I j)) = Match.idle (Axis I j) := by
      have hg : ∀ y, (Match.fromPair (Pairing.trivial (Axis I j))).get y = none := by
        intro y
        simp [Match.fromPair,Match.ofPairMate,Pairing.trivial]
      cases he : Match.fromPair (Pairing.trivial (Axis I j)) with
      | mk get free once =>
        have hh : get = fun _ => none := funext fun y => by simpa only [he] using hg y
        subst get
        rfl
    simp [padPiece,pieceTick,padPairs,h,hm,Tick.idle]

end BSV2.Tensor.Padding

