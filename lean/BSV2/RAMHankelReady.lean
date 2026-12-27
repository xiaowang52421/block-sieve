import BSV2.RAMHankelPlan

/-! Separate control data from the three coefficient streams. Data below the cut survive all update loops. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

variable {L M Q U a d src dst tmp cut : X → ℕ} {P : X → Plan b}
variable {D : ∀ x, Data b (L x) (P x).inputs (M x)}

def Lookup (Γ : Frame X) (P : X → Plan b) (cut : X → ℕ)
    (W : ∀ x, Fin (P x).tags → ℕ → ZMod b) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    (∀ y, ∀ i < cut (f y), Δ.mem y i = Γ.mem (f y) i) →
    ∀ ⦃t : ∀ y, Fin (P (f y)).tags⦄ ⦃i : Y → ℕ⦄,
    Quick Δ (fun y => (t y).val) → Quick Δ i → (∀ y, i y < (P (f y)).width) →
    Quick Δ (fun y => (W (f y) (t y) (i y)).val)

structure Ready (Γ : Frame X) (P : X → Plan b) (cut : X → ℕ) : Prop where
  inputs : Frozen Γ (fun x => (P x).inputs)
  outputs : Frozen Γ (fun x => (P x).outputs)
  tags : Frozen Γ (fun x => (P x).tags)
  terms : Frozen Γ (fun x => (P x).terms)
  span : Frozen Γ (fun x => (P x).span)
  count : Frozen Γ (fun x => (P x).count)
  fromIdx : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃t : ∀ y, Fin (P (f y)).tags⦄ ⦃i : ∀ y, Fin (P (f y)).count⦄,
    Quick Δ (fun y => (t y).val) → Quick Δ (fun y => (i y).val) →
    Quick Δ (fun y => ((P (f y)).atInput (t y) (i y)).val)
  toIdx : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃r : ∀ y, Fin (P (f y)).outputs⦄ ⦃h : ∀ y, Fin (P (f y)).terms⦄,
    Quick Δ (fun y => (r y).val) → Quick Δ (fun y => (h y).val) →
    Quick Δ (fun y => ((P (f y)).atOutput (r y) (h y)).val)
  idx : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃r : ∀ y, Fin (P (f y)).outputs⦄, Quick Δ (fun y => (r y).val) →
    Quick Δ (fun y => ((P (f y)).shift (r y)).val)
  pre : Lookup Γ P cut (fun x => (P x).pre)
  core : Lookup Γ P cut (fun x => (P x).core)
  post : Lookup Γ P cut (fun x => (P x).post)

end BSV2.RAM.Hankel
