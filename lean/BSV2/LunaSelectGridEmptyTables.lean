import BSV2.LunaSectionGridPadPieces
import BSV2.LunaReachGenericEquivalent
import BSV2.LunaScaleGridEntry

/-! Singleton padding preserves uniform local generation. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync Tensor SparseCount
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {h : Atlas Γ U} {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}

theorem pieceSchedule_idlePiece (i : Fin G) (k : ℕ)
    {J : Fin G → Type} [∀ j, Fintype (J j)] {R : Type} [CommRing R] :
    pieceSchedule (Tensor.pieces1 ([] : List (Piece J R))) i k = Tick.idle R (J i) := by
  cases k <;> rfl

theorem LocalTables.pieces1 (w : LocalTables h E ps) :
    LocalTables h E (fun x => Tensor.pieces1 (ps x)) := by
  apply LocalTables.ofVisible
  · exact (w.length.add ((Calc.const 1).sub w.length)).congr (fun x => by
      rw [Tensor.pieces1_length]
      omega)
  · intro B Δ f t a ca ha i hi
    let u := (Request.into Γ m).trans t
    have d : Detect Δ (fun y => 0 < (ps (f y).1).length) :=
      (Calc.const 0).less (w.length.scope u)
    apply Entry.cases d
    · intro C Θ g r hp
      have hn (z : C) : ps (f (g z)).1 ≠ [] := List.ne_nil_of_length_pos (hp z)
      have v := w.visible (t.trans r) (ca.scope r)
        (fun z => by
          have hz := ha (g z)
          change a (g z) < (Tensor.pieces1 (ps (f (g z)).1)).length at hz
          rw [Tensor.pieces1_eq_self (hn z)] at hz
          exact hz) (hi.scope r)
      exact v.congr
        (fun z => by
          change pieceSchedule (ps (f (g z)).1) (f (g z)).2 (a (g z)) = _
          simp only [localSchedule, Tensor.pieces1_eq_self (hn z)])
        (fun _ => rfl)
    · intro C Θ g r hp
      have hn (z : C) : ps (f (g z)).1 = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos (hp z))
      exact (Entry.idle _ _ (hi.scope r)).congr
        (fun z => by
          change Tick.idle _ _ = pieceSchedule (Tensor.pieces1 (ps (f (g z)).1))
            (f (g z)).2 (a (g z))
          rw [hn z]
          exact (pieceSchedule_idlePiece _ _).symm)
        (fun _ => rfl)

end BSV2.RAM.Gen

