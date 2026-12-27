import BSV2.GenGridVisible

/-! A physical clock for any half-open interval of individual stages.
Stages outside the interval use identities, keeping all offsets fixed. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

def partTick {T X : Type} [CommRing T] (u v : Tick T X) : Tick T X :=
  ⟨u.src,u.scale,v.combine⟩

def keepTick {T X : Type} [CommRing T] (a c j : ℕ) (u : Tick T X) :=
  if a≤j ∧ j<c then u else Tick.idle T X

def cutTick {T X : Type} [CommRing T] (a c j : ℕ) (u : Tick T X) :=
  partTick (keepTick a c (2*j) u) (keepTick a c (2*j+1) u)

variable {a c k : A → ℕ} [Fact (1<b)]

theorem Entry.keep (h : Entry D E P i) (hi : D.Known i)
    (ca : Calc Γ a) (cc : Calc Γ c) (ck : Calc Γ k) :
    Entry D E (fun x => keepTick (a x) (c x) (k x) (P x)) i := by
  have p := ((ck.less ca).neg.and (ck.less cc)).congr (Q:=fun x => a x≤k x ∧ k x<c x)
    (fun _ => by omega)
  apply Entry.cases p
  · intro B Δ f t e
    exact (h.scope t).congr (fun y => (ite_eq_left (e y)).symm) (fun _ => rfl)
  intro B Δ f t e
  have v : Entry (D.scope t) (E.scope t)
      (fun y => Tick.idle _ (I (f y))) (fun y => i (f y)) :=
    ⟨hi.scope t,.one _,.none _⟩
  exact v.congr (fun y => (ite_eq_right (e y)).symm) (fun _ => rfl)

theorem Issued.cut {L : ∀ x, ℕ → Tick (AdjoinRoot (Q x)) (I x)}
    (h : Issued D E n L) (ca : Calc Γ a) (cc : Calc Γ c) :
    Issued D E n (fun x j => cutTick (a x) (c x) j (L x j)) := by
  intro B Δ f t j cj hj i hi
  have v := h t cj hj hi
  have d := (Calc.const 2).mul cj
  have u := v.keep hi (ca.scope t) (cc.scope t) d
  have w := v.keep hi (ca.scope t) (cc.scope t) (d.add (.const 1))
  exact ⟨u.source,u.scale,w.link⟩

end BSV2.RAM.Gen
