import BSV2.AppendixAxisIndex

/-!
Dispatching a query on finite tags or bounded selectors. All branches
must be compiled on their exact input domains. Selection adds no oracle
to the RAM expression.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K X : Type} {Γ : Frame X} {A B : X → Type} {p q : X → ℕ}
  {c : ∀ x, A x ≃ Fin (p x)} {d : ∀ x, B x ≃ Fin (q x)}
  {n : ℕ} {r : K ≃ Fin n}

def Selection (Γ : Frame X) (H : ∀ (Y : Type), Frame Y → (Y → X) → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f → ∀ v : Y → ℕ,
  (∀ ⦃Z : Type⦄ ⦃Ξ : Frame Z⦄ ⦃g : Z → Y⦄, View Δ Ξ g → H Z Ξ (f ∘ g) →
    Quick Ξ (fun z => v (g z))) → Quick Δ v

variable {H : ∀ (Y : Type), Frame Y → (Y → X) → Prop}

theorem Selection.indexed {P : ∀ x, DAG K (A x) (B x)} (h : Selection Γ H)
    (k : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f → H Y Δ f →
      Indexed Δ r (fun y => c (f y)) (fun y => d (f y)) (fun y => P (f y))) :
    Indexed Γ r c d P := by
  refine ⟨h (.refl Γ) _ (fun _ _ _ t he => (k t he).inputs),
    h (.refl Γ) _ (fun _ _ _ t he => (k t he).outputs),
    h (.refl Γ) _ (fun _ _ _ t he => (k t he).count),?_,?_⟩
  · intro Y Δ f t i hi
    have b (Z : Type) (Ξ : Frame Z) (g : Z → Y) (s : View Δ Ξ g)
        (he : H Z Ξ (f ∘ g)) :=
      (k (t.trans s) he).gate (.refl Ξ) (i:=fun z => i (g z)) (hi.scope s)
    exact ⟨h t (fun y => (r ((P (f y)).gate (i y)).a).val)
        (fun _ _ _ s he => (b _ _ _ s he).a),
      h t (fun y => (r ((P (f y)).gate (i y)).b).val)
        (fun _ _ _ s he => (b _ _ _ s he).b),
      h t (fun y => Tape.offset (c (f y)) ((P (f y)).gate (i y)).left)
        (fun _ _ _ s he => (b _ _ _ s he).left),
      h t (fun y => Tape.offset (c (f y)) ((P (f y)).gate (i y)).right)
        (fun _ _ _ s he => (b _ _ _ s he).right)⟩
  · intro Y Δ f t i hi
    unfold Pointer
    exact h t _ (fun _ _ _ s he => (k (t.trans s) he).output (.refl _) (hi.scope s))

theorem Selection.quick {v : X → ℕ} (h : Selection Γ H)
    (k : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f → H Y Δ f →
      Quick Δ (fun y => v (f y))) :
    Quick Γ v := h (.refl Γ) v (fun _ _ _ t he => k t he)

end BSV2.Appendix.Gen.Emit
