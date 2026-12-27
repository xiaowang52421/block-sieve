import BSV2.GenBookPair

/-! Computing the three fields of a clocked row in a common
generator context. The matching field is a genuinely partial lookup. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

structure Entry (D : Book Γ I) (E : Ext Γ Q)
    (P : ∀ x, Tick (AdjoinRoot (Q x)) (I x)) (i : ∀ x, I x) : Prop where
  source : D.Known (fun x => (P x).src (i x))
  scale : Elt E (fun x => (P x).scale (i x))
  link : D.Maybe (fun x => (P x).combine.get (i x))

theorem Entry.scope (h : Entry D E P i) (t : Link Γ Δ f) :
    Entry (D.scope t) (E.scope t) (fun y => P (f y)) (fun y => i (f y)) :=
  ⟨h.source.scope t,h.scale.scope t,h.link.scope t⟩

theorem Entry.congr (h : Entry D E P i) (e : ∀ x, P x=R x) (v : ∀ x, i x=j x) :
    Entry D E R j := (funext v : i=j) ▸ (funext e : P=R) ▸ h

theorem Entry.cases {p : A → Prop} (c : Detect Γ p)
    (yes : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f, (∀ y, p (f y)) →
      Entry (D.scope t) (E.scope t) (fun y => P (f y)) (fun y => i (f y)))
    (no : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f, (∀ y, ¬p (f y)) →
      Entry (D.scope t) (E.scope t) (fun y => P (f y)) (fun y => i (f y))) :
    Entry D E P i :=
  ⟨c.cases (fun t k => (yes t k).source) (fun t k => (no t k).source),
    Elt.cases c (fun t k => (yes t k).scale) (fun t k => (no t k).scale),
    c.cases (fun t k => (yes t k).link) (fun t k => (no t k).link)⟩

def Issued (D : Book Γ I) (E : Ext Γ Q) (n : A → ℕ)
    (p : ∀ x, ℕ → Tick (AdjoinRoot (Q x)) (I x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃a : B → ℕ⦄, Calc Δ a → (∀ y, a y<n (f y)) →
      ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i →
        Entry (D.scope t) (E.scope t) (fun y => p (f y) (a y)) i

def Tape (D : Book Γ I) (E : Ext Γ Q) (n : A → ℕ)
    (F : ∀ x, Endo (AdjoinRoot (Q x)) (I x)) :=
  ∃ p, Issued D E n p ∧ ∀ x, Sync.run (p x) (n x) = F x

theorem Tape.scope (h : Tape D E n F) (t : Link Γ Δ f) :
    Tape (D.scope t) (E.scope t) (fun y => n (f y)) (fun y => F (f y)) := by
  obtain ⟨p,c,k⟩ := h
  exact ⟨fun y => p (f y),fun _ _ _ r _ a ha _ hi => c (t.trans r) a ha hi,fun _ => k _⟩

theorem Tape.congr (h : Tape D E n F) (v : ∀ x a i, F x a i=G x a i) :
    Tape D E n G :=
  (show F=G from funext fun x => funext fun a => funext (v x a)) ▸ h

end BSV2.RAM.Gen
