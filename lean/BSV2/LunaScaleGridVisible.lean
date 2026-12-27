import BSV2.LunaScaleGridEntry
import BSV2.LunaReachGenericVisible

/-! The padded local schedule is uniformly visible from the original
local tables. Each request can select an old or a new axis independently. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync Tensor Tensor.Padding SparseCount
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m : A → ℕ} {I : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {h : Atlas Γ U} {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))}

theorem padded_query
    (v : h.Visible E (fun x => (ps x).length) (fun x => pieceSchedule (ps x)))
    (t : Link Γ Δ f) (j : ∀ y, Fin (padded (m (f y))))
    (cj : Calc Δ (fun y => (j y).val)) {a : B → ℕ} (ca : Calc Δ a)
    (ha : ∀ y, a y < (ps (f y)).length)
    {i : ∀ y, Axis (I (f y)) (j y)}
    (hi : ((paddedAtlas h).atAxis t (j:=j) cj).Known i) :
    Entry ((paddedAtlas h).atAxis t (j:=j) cj) (E.scope t)
      (fun y => pieceSchedule ((ps (f y)).map (padPiece (G:=padded (m (f y)))))
        (j y) (a y)) i := by
  classical
  have d : Detect Δ (fun y => (j y).val < m (f y)) := cj.less (h.count.scope t)
  apply Entry.cases d
  · intro C Θ g u hp
    let j' (z : C) : Fin (m (f (g z))) := ⟨(j (g z)).val,hp z⟩
    let e (z : C) : Axis (I (f (g z))) (j (g z)) ≃ I (f (g z)) (j' z) :=
      axisEquiv (j (g z)) (hp z)
    let i' (z : C) := e z (i (g z))
    have hi' : (h.atAxis (t.trans u) (j:=j') (cj.scope u)).Known i' := by
      apply (hi.scope u).calc.congr
      intro z
      exact padKeys_old (U:=U) (f (g z)) (j (g z)) (hp z) (i (g z))
    have old := (v.atGroup (t.trans u) (j:=j') (cj.scope u)) (.refl Θ) (ca.scope u)
      (fun z => ha (g z)) hi'
    refine Entry.reindex
      (D := h.atAxis (t.trans u) (j:=j') (cj.scope u))
      (D' := ((paddedAtlas h).atAxis t (j:=j) cj).scope u)
      (P := fun z => pieceSchedule (ps (f (g z))) (j' z) (a (g z)))
      (R := fun z => pieceSchedule ((ps (f (g z))).map (padPiece (G:=padded (m (f (g z))))))
        (j (g z)) (a (g z)))
      (i := fun z => i (g z)) e (fun z => axis_card_old (j (g z)) (hp z))
      (fun z y => padKeys_old (U:=U) (f (g z)) (j (g z)) (hp z) y) ?_ ?_ ?_ old
    · intro z
      have he := (schedule_pad_old (ps (f (g z))) (j (g z)) (hp z) (a (g z)) (i (g z))).1
      change e z ((pieceSchedule _ _ _).src _) = _
      rw [he,Equiv.apply_symm_apply]
    · intro z
      exact (schedule_pad_old (ps (f (g z))) (j (g z)) (hp z) (a (g z)) (i (g z))).2.1
    · intro z
      exact (schedule_pad_old (ps (f (g z))) (j (g z)) (hp z) (a (g z)) (i (g z))).2.2
  · intro C Θ g u hp
    exact (Entry.idle _ _ (hi.scope u)).congr
      (fun z => (schedule_pad_new (ps (f (g z))) (j (g z)) (hp z) (a (g z))).symm)
      (fun _ => rfl)

theorem padded_visible
    (v : h.Visible E (fun x => (ps x).length) (fun x => pieceSchedule (ps x))) :
    (paddedAtlas h).Visible E (fun x => (ps x).length)
      (fun x => pieceSchedule ((ps x).map (padPiece (G:=padded (m x))))) := by
  intro B Δ f t a ca ha i hi
  let u := (Request.into Γ (fun x => padded (m x))).trans t
  let j (y : B) : Fin (padded (m (f y).1)) := (f y).2
  have cj : Calc Δ (fun y => (j y).val) :=
    (Request.index (paddedAtlas h).count.wide).scope t
  have hi' : ((paddedAtlas h).atAxis u (j:=j) cj).Known i := hi
  exact padded_query v u j cj ca ha hi'

end BSV2.RAM.Gen




