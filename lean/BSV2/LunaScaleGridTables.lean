import BSV2.LunaScaleGridVisible
import BSV2.LunaReachGenericEquivalent

/-! The local-table interface is preserved by singleton padding. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync Tensor Tensor.Padding SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ} {I : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (I x i)] {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {h : Atlas Γ U} {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}

noncomputable def paddedPieces (ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))) (x : A) :=
  (ps x).map (padPiece (G:=padded (m x)))

theorem LocalTables.pad (w : LocalTables h E ps) :
    LocalTables (paddedAtlas h) E (paddedPieces ps) := by
  apply LocalTables.ofVisible
  · exact w.length.congr fun x => by simp only [paddedPieces,List.length_map]
  · change (paddedAtlas h).Visible E (fun x => (paddedPieces ps x).length)
      (fun x => pieceSchedule ((ps x).map (padPiece (G:=padded (m x)))))
    simpa only [paddedPieces,List.length_map] using (padded_visible w.visible)

end BSV2.RAM.Gen


