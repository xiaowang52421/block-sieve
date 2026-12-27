import BSV2.AppendixSubsetLayout

/-!
An indexed family supports any requested width at most t. At a
passive-symbol node we may therefore query the required subtable
using the weight of the current mask.
-/
namespace BSV2.Appendix.Gen.Emit
variable {X Y K D : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {q m : ℕ} {t : X → ℕ} {r : K ≃ Fin q} {e : D ≃ Fin m}
  {P : X → ∀ k, PowerTable K D k}

def Powers (Γ : Frame X) (t : X → ℕ) (r : K ≃ Fin q) (e : D ≃ Fin m)
    (P : X → ∀ k, PowerTable K D k) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Brief Δ i → (∀ y, i y ≤ t (f y)) →
      Indexed Δ r (fun y => wordCode e (i y)) (fun y => wordCode e (i y))
        (fun y => P (f y) (i y))

namespace Powers

theorem scope (h : Powers Γ t r e P) (p : View Γ Δ f) :
    Powers Δ (fun y => t (f y)) r e (fun y => P (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem restrict {k : X → ℕ} (h : Powers Γ t r e P) (h₁ : ∀ x, k x ≤ t x) :
    Powers Γ k r e P :=
  fun _ _ _ p _ hi he => h p hi (fun y => (he y).trans (h₁ _))

theorem weights (h : Powers Γ t r e P) :
    Weights Γ t (fun x i => (P x i).count) := fun _ _ _ p _ hi he => (h p hi he).count

theorem size (h : Powers Γ t r e P) (ht : Brief Γ t) :
    Quick Γ (fun x => m^t x) := (h (.refl Γ) ht (fun _ => le_rfl)).inputs

theorem subTable (h : Powers Γ t r e P) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => (m+1)^t x))
    {s : ∀ x, Finset (Fin (t x))} (hs : Selected Γ s) :
    Indexed Γ r (fun x => wordCode (optCode e) (t x))
      (fun x => subCode e (s x)) (fun x => Gen.subTable (s x) (P x (s x).card)) := by
  have hn := hs.card ht
  have he := h (.refl Γ) hn (fun _ => card_mask _)
  have hu := he.input ((Quick.const _).power ht hw) (hs.spread ht hw)
  exact hu.post he.outputs (fun _ _ _ _ _ hi => hi)

theorem passiveCount (h : Powers Γ t r e P) (ht : Brief Γ t)
    (hw : Wide Γ (fun x => 2^t x)) :
    Quick Γ (fun x => (passive (P x) (t x)).count) := by
  have hm := h.weights.mass ht ht (.const 0) hw (fun _ => (zero_add _).le)
  exact hm.congr (fun _ => by
    simp only [passive_count,mass_sets]
    apply Finset.sum_congr rfl
    intro _ _
    rw [zero_add])

end Powers
end BSV2.Appendix.Gen.Emit
