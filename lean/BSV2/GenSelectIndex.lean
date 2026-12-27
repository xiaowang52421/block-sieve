import BSV2.GenSubset

/-! Recover the selected position by testing its ordinal, with a
unique match in the full book. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
open Grid.Prefix
variable {D : Book Γ I} {U : Book Γ J} {V : Book Γ K} {S : ∀ x, Finset (I x)}

theorem Chosen.includeVal (h : D.Chosen S) :
    h.book.Sends D (fun _ => Subtype.val) := by
  intro B Δ f t i hi
  apply (D.scope t).find (a:=fun y => some (i y).val)
  intro C Θ g u j hj
  have q := t.trans u
  have h₁ := h q hj
  have c := (h.scope q).rank hj.calc (fun _ => (D.num_lt ..).le)
  apply (h₁.and (c.test (hi.calc.scope u))).congr
  intro z
  change (j z ∈ S (f (g z)) ∧ Grid.Prefix.count _ _ _ = Grid.Prefix.count
    (S (f (g z))) (D.num _) (D.num _ (i (g z)).val)) ↔ some (i (g z)).val=some (j z)
  constructor
  · rintro ⟨hm,he⟩
    exact congrArg some (inject (D.num_inj _) (i (g z)).property hm he.symm)
  intro he
  rw [← Option.some.inj he]
  exact ⟨(i (g z)).property,rfl⟩

theorem other {X Y : Type} {z : X ⊕ Y} (h : ¬∃ i, z=Sum.inl i) :
    ∃ j, z=Sum.inr j := by
  cases z with
  | inl i => exact (h ⟨i,rfl⟩).elim
  | inr i => exact ⟨i,rfl⟩

theorem Sends.join {a : ∀ x, I x → K x} {r : ∀ x, J x → K x}
    (ha : D.Sends V a) (hb : U.Sends V r) :
    (D.sum U).Sends V (fun x => Sum.elim (a x) (r x)) := by
  intro B Δ f t i hi
  have h : ((D.scope t).sum (U.scope t)).Known i := hi
  apply h.isLeft.cases
  · intro C Θ g u he
    choose k hk using he
    have hh : (((D.scope t).scope u).sum ((U.scope t).scope u)).Known (fun z => i (g z)) :=
      h.scope u
    exact (ha (t.trans u) (hh.left hk)).calc.congr fun z => by simp only [hk z]; rfl
  intro C Θ g u he
  choose k hk using fun z => other (he z)
  have hh : (((D.scope t).scope u).sum ((U.scope t).scope u)).Known (fun z => i (g z)) :=
    h.scope u
  exact (hb (t.trans u) (hh.right hk)).calc.congr fun z => by simp only [hk z]; rfl

theorem Sends.comp {a : ∀ x, I x → J x} {r : ∀ x, J x → K x}
    (ha : D.Sends U a) (hb : U.Sends V r) :
    D.Sends V (fun x => r x ∘ a x) :=
  fun _ _ _ t _ hi => hb t (ha t hi)

theorem Sends.inl (D : Book Γ I) (U : Book Γ J) :
    D.Sends (D.sum U) (fun _ => Sum.inl) :=
  fun _ _ _ t _ hi => hi.inl (U.scope t)

theorem Sends.inr (D : Book Γ I) (U : Book Γ J) :
    U.Sends (D.sum U) (fun _ => Sum.inr) :=
  fun _ _ _ t _ hi => hi.inr (D.scope t)

end Book

end BSV2.RAM.Gen
