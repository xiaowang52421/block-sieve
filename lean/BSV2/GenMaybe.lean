import BSV2.GenBook

/-! A partial lookup uses the size of the numbered set as sentinel.
The encoding also handles an empty set. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}

namespace Book
variable {D : Book Γ I} {U : Book Γ J} {a b : ∀ x, Option (I x)}

def pack (D : Book Γ I) (x : A) (i : Option (I x)) := i.elim (D.size x) (D.num x)

def Maybe (D : Book Γ I) (a : ∀ x, Option (I x)) :=
  Calc Γ (fun x => D.pack x (a x))

theorem Maybe.calc (h : D.Maybe a) : Calc Γ (fun x => D.pack x (a x)) := h

theorem Maybe.scope (h : D.Maybe a) (t : Link Γ Δ f) :
    (D.scope t).Maybe (fun y => a (f y)) := h.calc.scope t

theorem Maybe.congr (h : D.Maybe a) (e : ∀ x, a x=b x) : D.Maybe b :=
  (funext e : a=b) ▸ h

theorem Maybe.none (D : Book Γ I) : D.Maybe (fun _ => Option.none) := D.count

theorem Known.some {i : ∀ x, I x} (h : D.Known i) : D.Maybe (fun x => Option.some (i x)) :=
  h

theorem Maybe.blank (h : D.Maybe a) : Detect Γ (fun x => a x=Option.none) := by
  apply (h.calc.test D.count).congr
  intro x
  cases a x with
  | none => simp [pack]
  | some i => exact iff_of_false (D.num_lt x i).ne (by simp)

theorem Maybe.item {i : ∀ x, I x} (h : D.Maybe a) (e : ∀ x, a x=some (i x)) :
    D.Known i := h.congr e

theorem Maybe.map {r : ∀ x, I x → J x} (h : D.Maybe a)
    (k : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃i : ∀ y, I (f y)⦄, (D.scope t).Known i →
        (U.scope t).Known (fun y => r (f y) (i y))) :
    U.Maybe (fun x => (a x).map (r x)) := by
  apply h.blank.cases
  · intro B Δ f t e
    exact (U.count.scope t).congr fun y => by simp [e y,pack]
  intro B Δ f t e
  choose i hi using fun y => Option.ne_none_iff_exists'.mp (e y)
  exact (k t ((h.scope t).item hi)).calc.congr fun y => by simp only [hi y]; rfl

end Book

end BSV2.RAM.Gen
