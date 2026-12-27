import BSV2.GenElements

/-! Selecting elements and testing the period of a marked component. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed
variable {A : Type} {Γ : Scope A} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v w : ∀ x, AdjoinRoot (Q x)} {P : A → Prop}

theorem Elt.cases (h : Detect Γ P)
    (yes : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      (∀ y, P (f y)) → Elt (E.scope p) (fun y => v (f y)))
    (no : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      (∀ y, ¬P (f y)) → Elt (E.scope p) (fun y => v (f y))) : Elt E v := by
  apply Elt.make
  intro B Δ f p i ci hi
  apply (h.scope p).cases
  · intro C Θ g q hh
    exact (yes (p.trans q) hh).get (ci.scope q) (fun _ => hi _)
  intro C Θ g q hh
  exact (no (p.trans q) hh).get (ci.scope q) (fun _ => hi _)

theorem Elt.branch [DecidablePred P] (h : Detect Γ P)
    (yes : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      (∀ y, P (f y)) → Elt (E.scope p) (fun y => v (f y)))
    (no : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ p : Link Γ Δ f,
      (∀ y, ¬P (f y)) → Elt (E.scope p) (fun y => w (f y))) :
    Elt E (fun x => if P x then v x else w x) :=
  Elt.cases h (fun p hy => (yes p hy).congr fun y => (ite_eq_left (hy y)).symm)
    (fun p hn => (no p hn).congr fun y => (ite_eq_right (hn y)).symm)

theorem Elt.ite [DecidablePred P] (h : Detect Γ P) (hv : Elt E v) (hw : Elt E w) :
    Elt E (fun x => if P x then v x else w x) :=
  Elt.branch h (fun p _ => hv.scope p) (fun p _ => hw.scope p)

theorem Elt.size [Fact b.Prime] {D : A → ℕ} (h : Elt E v)
    (cd : Calc Γ D) (hd : Short Γ.toFrame D) :
    Calc Γ (fun x => Seed.size (v x) (D x)) := by
  unfold Seed.size
  refine Calc.add (cd.locate hd ?_) (.const 1)
  intro B Δ f p i ci hi
  have si : Short Δ.toFrame i := (p.short hd).mono fun y => (hi y).le
  have gen := Elt.gen (E.scope p)
  exact ((h.scope p).mul ((gen.towers b (ci.add (.const 1))
    (si.add (.const 1))).sub gen)).isZero

end BSV2.RAM.Gen
