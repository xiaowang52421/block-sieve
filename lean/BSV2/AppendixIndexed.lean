import BSV2.AppendixPointers

/-!
Random access to a large DAG. Counts, each of the four gate words,
and each output offset must be obtained from the same run parameters
within a polynomial of the control base.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {I J O : X → Type} {p q u : X → ℕ} {c : ∀ x, I x ≃ Fin (p x)}
  {d : ∀ x, J x ≃ Fin (q x)} {e : ∀ x, O x ≃ Fin (u x)}
  {b : ℕ} {r : K ≃ Fin b}

structure Fields (Γ : Frame X) (r : K ≃ Fin b) (c : ∀ x, I x ≃ Fin (p x))
    (g : ∀ x, Gate K (I x ⊕ ℕ)) : Prop where
  a : Scalar Γ r (fun x => (g x).a)
  b : Scalar Γ r (fun x => (g x).b)
  left : Pointer Γ c (fun x => (g x).left)
  right : Pointer Γ c (fun x => (g x).right)

structure Indexed (Γ : Frame X) (r : K ≃ Fin b) (c : ∀ x, I x ≃ Fin (p x))
    (e : ∀ x, O x ≃ Fin (u x)) (P : ∀ x, DAG K (I x) (O x)) : Prop where
  inputs : Quick Γ p
  outputs : Quick Γ u
  count : Quick Γ (fun x => (P x).count)
  gate : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
    ∀ ⦃i : ∀ y, Fin (P (f y)).count⦄, Quick Δ (fun y => (i y).val) →
      Fields Δ r (fun y => c (f y)) (fun y => (P (f y)).gate (i y))
  output : Routing Γ e c (fun x => (P x).output)

namespace Fields
variable {g h : ∀ x, Gate K (I x ⊕ ℕ)}

theorem scope (hg : Fields Γ r c g) (t : View Γ Δ f) :
    Fields Δ r (fun y => c (f y)) (fun y => g (f y)) :=
  ⟨hg.a.scope t,hg.b.scope t,hg.left.scope t,hg.right.scope t⟩

theorem congr (hg : Fields Γ r c g) (he : ∀ x, g x=h x) : Fields Γ r c h :=
  (funext he : g=h) ▸ hg

theorem cases {P : X → Prop} (hp : Test Γ P)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, P (f y)) → Fields Δ r (fun y => c (f y)) (fun y => g (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬P (f y)) → Fields Δ r (fun y => c (f y)) (fun y => g (f y))) :
    Fields Γ r c g :=
  ⟨hp.casesOn (a:=fun x => (r (g x).a).val)
      (fun t h => (yes t h).a) (fun t h => (no t h).a),
    hp.casesOn (a:=fun x => (r (g x).b).val)
      (fun t h => (yes t h).b) (fun t h => (no t h).b),
    hp.casesOn (a:=fun x => Tape.offset (c x) (g x).left)
      (fun t h => (yes t h).left) (fun t h => (no t h).left),
    hp.casesOn (a:=fun x => Tape.offset (c x) (g x).right)
      (fun t h => (yes t h).right) (fun t h => (no t h).right)⟩

theorem offset {s : ∀ x, I x → Ref (J x)} {n : X → ℕ}
    (hg : Fields Γ r c g) (hp : Quick Γ p) (hq : Quick Γ q) (hs : Routing Γ c d s)
    (hn : Quick Γ n) :
    Fields Γ r d (fun x => (g x).route (DAG.offset (s x) (n x))) :=
  ⟨hg.a,hg.b,hg.left.offset hp hq hs hn,hg.right.offset hp hq hs hn⟩

end Fields

namespace Indexed
variable {P Q : ∀ x, DAG K (I x) (O x)}

theorem scope (h : Indexed Γ r c e P) (t : View Γ Δ f) :
    Indexed Δ r (fun y => c (f y)) (fun y => e (f y)) (fun y => P (f y)) :=
  ⟨h.inputs.scope t,h.outputs.scope t,h.count.scope t,
    fun _ _ _ s => h.gate (t.trans s),h.output.scope t⟩

theorem congr (h : Indexed Γ r c e P) (he : ∀ x, P x=Q x) : Indexed Γ r c e Q :=
  (funext he : P=Q) ▸ h

theorem cases {A : X → Prop} (ha : Test Γ A)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, A (f y)) → Indexed Δ r (fun y => c (f y)) (fun y => e (f y)) (fun y => P (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, ¬A (f y)) → Indexed Δ r (fun y => c (f y)) (fun y => e (f y)) (fun y => P (f y))) :
    Indexed Γ r c e P := by
  refine ⟨ha.casesOn (fun t h => (yes t h).inputs) (fun t h => (no t h).inputs),
    ha.casesOn (fun t h => (yes t h).outputs) (fun t h => (no t h).outputs),
    ha.casesOn (fun t h => (yes t h).count) (fun t h => (no t h).count),?_,?_⟩
  · intro Y Δ f t i hi
    apply Fields.cases (ha.scope t)
    · exact fun s h => (yes (t.trans s) h).gate (.refl _)
        (i:=fun z => i _) (hi.scope s)
    · exact fun s h => (no (t.trans s) h).gate (.refl _)
        (i:=fun z => i _) (hi.scope s)
  · intro Y Δ f t i hi
    unfold Pointer
    apply (ha.scope t).casesOn
    · exact fun s h => (yes (t.trans s) h).output (.refl _) (hi.scope s)
    · exact fun s h => (no (t.trans s) h).output (.refl _) (hi.scope s)

end Indexed
end BSV2.Appendix.Gen.Emit
