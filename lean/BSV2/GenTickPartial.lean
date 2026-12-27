import BSV2.GenTickAdd

/-! A partial permutation with a computed target weight can be
added to a disjoint destination. Blank rows have zero contribution. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {r : ∀ x, J x → Option (I x)}
  {w : ∀ x, J x → AdjoinRoot (Q x)}

def Book.Picks (U : Book Γ J) (D : Book Γ I) (r : ∀ x, J x → Option (I x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, J (f y)⦄, (U.scope t).Known i →
      (D.scope t).Maybe (fun y => r (f y) (i y))

theorem Book.Picks.connect (hr : U.Picks D r)
    (hu : ∀ x i j t, r x i=some t → r x j=some t → i=j) :
    (D.sum U).Mates (fun x => Match.connect (r x) (hu x)) := by
  intro B Δ f t i hi
  have h : ((D.scope t).sum (U.scope t)).Known i := hi
  apply h.isLeft.cases
  · intro C Θ g u e
    choose _ he using e
    exact (((D.sum U).count.scope t).scope u).congr fun z => by simp only [he z]; rfl
  intro C Θ g u e
  choose j he using fun z => Book.other (e z)
  let l := t.trans u
  have z : ((D.scope l).sum (U.scope l)).Known (fun y => i (g y)) := h.scope u
  have v := (hr l (z.right he)).map (r:=fun _ => Sum.inl) (Sends.inl (D.scope l) (U.scope l))
  exact v.calc.congr fun y => by simp only [he y]; rfl

variable [Fact (1<b)] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]

theorem Tape.partialAdd (e : UnitOps E) (hr : U.Picks D r)
    (hu : ∀ x i j t, r x i=some t → r x j=some t → i=j)
    (hw : U.Values E w) {M : ∀ x, Matrix (J x) (I x) (AdjoinRoot (Q x))}
    (he : ∀ x i j, M x i j = if r x i=some j then w x i else 0) :
    Tape (D.sum U) E (fun _ => 6) (fun x => increment (M x)) := by
  apply (weighted e (hr.connect hu) (((Elt.zero E).broadcast D).join hw)).congr
  intro x a v
  cases v with
  | inl i => simp [Match.weighted,Match.connect,increment]
  | inr i =>
    simp only [Match.weighted,Match.connect,increment,Sum.elim_inr,Pi.add_apply,
      Function.comp_apply,Matrix.mulVec,dotProduct,he]
    cases r x i <;> simp [ite_mul]

end BSV2.RAM.Gen
