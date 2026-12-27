import BSV2.GenTickSeq

/-! Uniform generators for monomial and disjoint unit-shear ticks. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {s : ∀ x, Equiv.Perm (I x)} {w v : ∀ x, I x → AdjoinRoot (Q x)}
  {M : ∀ x, Match (I x)} {z : ∀ x, AdjoinRoot (Q x)}

def Book.Values (D : Book Γ I) (E : Ext Γ Q) (w : ∀ x, I x → AdjoinRoot (Q x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i →
      Elt (E.scope t) (fun y => w (f y) (i y))

def Book.Mates (D : Book Γ I) (M : ∀ x, Match (I x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i →
      (D.scope t).Maybe (fun y => (M (f y)).get (i y))

theorem Book.Values.scope (h : D.Values E w) (t : Link Γ Δ f) :
    (D.scope t).Values (E.scope t) (fun y => w (f y)) :=
  fun _ _ _ u _ hi => h (t.trans u) hi

theorem Book.Mates.scope (h : D.Mates M) (t : Link Γ Δ f) :
    (D.scope t).Mates (fun y => M (f y)) :=
  fun _ _ _ u _ hi => h (t.trans u) hi

theorem Elt.broadcast (h : Elt E z) (D : Book Γ I) : D.Values E (fun x _ => z x) :=
  fun _ _ _ t _ _ => h.scope t

namespace Tape

theorem move (hs : D.Sends D (fun x => s x)) (hw : D.Values E w) :
    Tape D E (fun _ => 1) (fun x a i => w x i * a (s x i)) := by
  refine ⟨fun x _ => ⟨s x,w x,Match.idle _⟩,?_,fun x => ?_⟩
  · intro B Δ f t a _ _ i hi
    exact ⟨hs t hi,hw t hi,.none _⟩
  funext a
  exact Match.idle_act _

theorem scale (hw : D.Values E w) :
    Tape D E (fun _ => 1) (fun x a i => w x i*a i) :=
  move (s:=fun _ => Equiv.refl _) (fun _ _ _ _ _ hi => hi) hw

theorem perm [Fact (1<b)] (E : Ext Γ Q) (hs : D.Sends D (fun x => s x)) :
    Tape D E (fun _ => 1) (fun x a i => a (s x i)) :=
  (move (s:=s) hs ((Elt.one E).broadcast D)).congr fun _ _ _ => one_mul _

theorem shear [Fact (1<b)] (E : Ext Γ Q) (hm : D.Mates M) :
    Tape D E (fun _ => 1) (fun x => (M x).act) := by
  refine ⟨fun x _ => ⟨Equiv.refl _,fun _ => 1,M x⟩,?_,fun x => ?_⟩
  · intro B Δ f t a _ _ i hi
    exact ⟨hi,.one _,hm t hi⟩
  funext a
  apply congrArg (M x).act
  funext i
  exact one_mul _

end Tape

end BSV2.RAM.Gen
