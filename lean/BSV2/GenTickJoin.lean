import BSV2.GenTickPower
import BSV2.GenSpare

/-! Synchronise independent left and right tapes on a disjoint sum.
The branch depends only on the row index. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {H : ∀ x, Endo (AdjoinRoot (Q x)) (J x)} {S : ∀ x, Tick (AdjoinRoot (Q x)) (J x)}

theorem Entry.inl (h : Entry D E P i) (U : Book Γ J)
    (S : ∀ x, Tick (AdjoinRoot (Q x)) (J x)) :
    Entry (D.sum U) E (fun x => (P x).either (S x)) (fun x => Sum.inl (i x)) :=
  ⟨h.source.inl U,h.scale,h.link.map (r:=fun _ => Sum.inl) (Book.Sends.inl D U)⟩

theorem Entry.inr {i : ∀ x, J x} (h : Entry U E S i) (D : Book Γ I)
    (P : ∀ x, Tick (AdjoinRoot (Q x)) (I x)) :
    Entry (D.sum U) E (fun x => (P x).either (S x)) (fun x => Sum.inr (i x)) :=
  ⟨h.source.inr D,h.scale,h.link.map (r:=fun _ => Sum.inr) (Book.Sends.inr D U)⟩

theorem run_both {X Y T : Type} [CommRing T] (p : ℕ → Tick T X)
    (q : ℕ → Tick T Y) (d : ℕ) :
    Sync.run (fun k => (p k).either (q k)) d = either (Sync.run p d) (Sync.run q d) := by
  induction d with
  | zero =>
    funext x y
    cases y <;> rfl
  | succ d ih =>
    rw [Sync.run,ih,Sync.run,Sync.run]
    funext x y
    cases y with
    | inl i => rw [Function.comp_apply,Tick.act_inl]; rfl
    | inr i => rw [Function.comp_apply,Tick.act_inr]; rfl

theorem Tape.join (h : Tape D E n F) (k : Tape U E n H) :
    Tape (D.sum U) E n (fun x => either (F x) (H x)) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  refine ⟨fun x a => (p x a).either (q x a),?_,fun x => ?_⟩
  · intro B Δ f t a ca ha i hi
    have h : ((D.scope t).sum (U.scope t)).Known i := hi
    apply Entry.cases h.isLeft
    · intro C Θ g u e
      choose j he using e
      let l := t.trans u
      have z : ((D.scope l).sum (U.scope l)).Known (fun y => i (g y)) := h.scope u
      have v := hp l (ca.scope u) (fun _ => ha _) (z.left he)
      exact (v.inl (U.scope l) (fun y => q (f (g y)) (a (g y)))).congr
        (fun _ => rfl) (fun y => (he y).symm)
    intro C Θ g u e
    choose j he using fun y => Book.other (e y)
    let l := t.trans u
    have z : ((D.scope l).sum (U.scope l)).Known (fun y => i (g y)) := h.scope u
    have v := hq l (ca.scope u) (fun _ => ha _) (z.right he)
    exact (v.inr (D.scope l) (fun y => p (f (g y)) (a (g y)))).congr
      (fun _ => rfl) (fun y => (he y).symm)
  rw [run_both,ep,eq]

end BSV2.RAM.Gen
