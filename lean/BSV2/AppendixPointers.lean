import BSV2.AppendixClippedTape

/-!
The RAM's address convention is used throughout generation. Offsets below
the input dimension name inputs, the dimension names zero, larger offsets
name computed gates. Every wire query and gate route has a fixed expression.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {I J O : X → Type} {p q u v : X → ℕ} {c : ∀ x, I x ≃ Fin (p x)}
  {d : ∀ x, J x ≃ Fin (q x)} {e : ∀ x, O x ≃ Fin (u x)}

def Wire (Γ : Frame X) (c : ∀ x, I x ≃ Fin (p x)) (d : ∀ x, J x ≃ Fin (q x))
    (g : ∀ x, I x → J x) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
    ∀ ⦃i : ∀ y, I (f y)⦄, Coded Δ (fun y => c (f y)) i →
      Coded Δ (fun y => d (f y)) (fun y => g (f y) (i y))

def Pointer (Γ : Frame X) (c : ∀ x, I x ≃ Fin (p x)) (a : ∀ x, Ref (I x)) :=
  Quick Γ (fun x => Tape.offset (c x) (a x))

def Routing (Γ : Frame X) (c : ∀ x, I x ≃ Fin (p x)) (d : ∀ x, J x ≃ Fin (q x))
    (g : ∀ x, I x → Ref (J x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
    ∀ ⦃i : ∀ y, I (f y)⦄, Coded Δ (fun y => c (f y)) i →
      Pointer Δ (fun y => d (f y)) (fun y => g (f y) (i y))

namespace Wire
variable {g : ∀ x, I x → J x}

theorem scope (h : Wire Γ c d g) (t : View Γ Δ f) :
    Wire Δ (fun y => c (f y)) (fun y => d (f y)) (fun y => g (f y)) :=
  fun _ _ _ b => h (t.trans b)

theorem atArg (h : Wire Γ c d g) {i : ∀ x, I x} (hi : Coded Γ c i) :
    Coded Γ d (fun x => g x (i x)) := h (.refl Γ) hi

theorem comp {k : ∀ x, J x → O x} (h : Wire Γ d e k) (l : Wire Γ c d g) :
    Wire Γ c e (fun x => k x ∘ g x) := fun _ _ _ t _ a => h t (l t a)

theorem congr (h : Wire Γ c d g) {k : ∀ x, I x → J x} (he : ∀ x i, g x i=k x i) :
    Wire Γ c d k := (show g=k by funext x i;exact he x i) ▸ h

theorem some (h : Wire Γ c d g) :
    Wire Γ c (fun x => optCode (d x)) (fun x i => Option.some (g x i)) :=
  fun _ _ _ t _ a => (h t a).num.add (.const 1)

theorem direct (h : Wire Γ c d g) :
    Routing Γ c d (fun x i => Option.some (.inl (g x i))) := fun _ _ _ t _ a => (h t a).num

end Wire

theorem Routing.scope {g : ∀ x, I x → Ref (J x)} (h : Routing Γ c d g) (t : View Γ Δ f) :
    Routing Δ (fun y => c (f y)) (fun y => d (f y)) (fun y => g (f y)) :=
  fun _ _ _ b => h (t.trans b)

namespace Pointer
variable {a b : ∀ x, Ref (I x)}

theorem num (h : Pointer Γ c a) : Quick Γ (fun x => Tape.offset (c x) (a x)) := h

theorem scope (h : Pointer Γ c a) (t : View Γ Δ f) :
    Pointer Δ (fun y => c (f y)) (fun y => a (f y)) := h.num.scope t

theorem congr (h : Pointer Γ c a) (he : ∀ x, a x=b x) : Pointer Γ c b :=
  (funext he : a=b) ▸ h

theorem zero (hp : Quick Γ p) : Pointer Γ c (fun _ => none) := hp

theorem input {i : ∀ x, I x} (hi : Coded Γ c i) :
    Pointer Γ c (fun x => some (.inl (i x))) := hi.num

theorem gate {k : X → ℕ} (hp : Quick Γ p) (hk : Quick Γ k) :
    Pointer Γ c (fun x => some (.inr (k x))) := (hp.add (.const 1)).add hk

theorem opt {i : ∀ x, Option (I x)} (hi : Coded Γ (fun x => optCode (c x)) i)
    (hp : Quick Γ p) : Pointer Γ c (fun x => (i x).map Sum.inl) := by
  unfold Pointer
  apply hi.splitOpt
  · exact fun t he => (hp.scope t).congr (fun y => by dsimp only;rw [he];rfl)
  · exact fun t _ h he => h.num.congr (fun y => by dsimp only;rw [he];rfl)

theorem cases (h : Pointer Γ c a) (hp : Quick Γ p)
    (zero : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, a (f y) = none) → Quick Δ (fun y => v (f y)))
    (input : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, I (f y)}, Coded Δ (fun y => c (f y)) i →
        (∀ y, a (f y) = some (.inl (i y))) → Quick Δ (fun y => v (f y)))
    (gate : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {k : Y → ℕ}, Quick Δ k →
        (∀ y, a (f y) = some (.inr (k y))) → Quick Δ (fun y => v (f y))) :
    Quick Γ v := by
  apply (h.num.less hp).casesOn
  · intro Y Δ f t he
    have aux (y : Y) : ∃ i, a (f y) = some (.inl i) := by
      specialize he y
      rcases hz : a (f y) with _|(_|_)
      · rw [hz,Tape.offset] at he; omega
      · exact ⟨_,rfl⟩
      · rw [hz,Tape.offset] at he; omega
    choose i hi using aux
    exact input t (i:=i) ((h.num.scope t).congr (fun y => by rw [hi,Tape.offset])) hi
  · intro Y Δ f t he
    apply ((h.num.scope t).equal (hp.scope t)).casesOn
    · intro Z Ξ g e hh
      apply zero (t.trans e)
      intro z
      specialize hh z
      dsimp only [Function.comp_apply]
      rcases hz : a (f (g z)) with _|(i|_)
      · rfl
      · rw [hz,Tape.offset] at hh; exact ((c _ i).isLt.ne hh).elim
      · rw [hz,Tape.offset] at hh; omega
    · intro Z Ξ g e hh
      have aux (z : Z) : ∃ k, a (f (g z)) = some (.inr k) := by
        specialize hh z
        specialize he (g z)
        rcases hz : a (f (g z)) with _|(i|_)
        · rw [hz,Tape.offset] at hh; contradiction
        · rw [hz,Tape.offset] at he; exact (he (c _ i).isLt).elim
        · exact ⟨_,rfl⟩
      choose k hk using aux
      let q := t.trans e
      apply gate q (k:=k) _ hk
      refine ((h.num.scope q).sub ((hp.scope q).add (.const 1))).congr ?_
      intro z
      simp only [Function.comp_apply,hk,Tape.offset,Nat.add_sub_cancel_left]

theorem offset {s : ∀ x, I x → Ref (J x)} {n : X → ℕ}
    (h : Pointer Γ c a) (hp : Quick Γ p) (hq : Quick Γ q) (hs : Routing Γ c d s)
    (hn : Quick Γ n) :
    Pointer Γ d (fun x => (a x).bind (DAG.offset (s x) (n x))) := by
  unfold Pointer
  apply h.cases hp
  · exact fun t he => (hq.scope t).congr (fun _ => by dsimp only;rw [he];rfl)
  · exact fun t _ hi he => (hs t hi).num.congr (fun _ => by dsimp only;rw [he];rfl)
  · exact fun t _ hk he => (((hq.scope t).add (.const 1)).add ((hn.scope t).add hk)).congr
      (fun _ => by dsimp only;rw [he];rfl)

end Pointer

theorem Wire.route {g : ∀ x, I x → Option (J x)}
    (h : Wire Γ c (fun x => optCode (d x)) g) (hq : Quick Γ q) :
    Routing Γ c d (fun x i => (g x i).map Sum.inl) :=
  fun _ _ _ t _ a => Pointer.opt (h t a) (hq.scope t)

end BSV2.Appendix.Gen.Emit
