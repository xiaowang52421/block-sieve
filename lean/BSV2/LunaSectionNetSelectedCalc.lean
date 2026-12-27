import BSV2.LunaSectionVDenseAtlas
import BSV2.LunaReachVDenseVolumeSelect
import BSV2.LunaReachVDenseVolume

/-! Compute the volume of the selected axes in the original scope. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit SparseCount
variable {A : Type} {Γ : Scope A} {m d : A → ℕ}
  {J : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (J x i)]

theorem selected_volume_pos (ha : ∀ x i, 0 < Fintype.card (J x i))
    (s : ∀ x, Fin (d x) → Fin (m x)) :
    ∀ x, 0 < Fintype.card (Address (fun i => J x (s x i))) := by
  intro x
  rw [← Radix.size_eq]
  exact Finset.prod_pos (fun i _ => ha x (s x i))

theorem selected_calc {U : ∀ x, Radix.Letters (J x)} (h : Atlas Γ U)
    {axes : ∀ x, Finset (Fin (m x))}
    (sel : ∀ x, Fin (d x) ≃ ↥(axes x))
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val)) (cd : Calc Γ d)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x)))) :
    Calc Γ (fun x => Fintype.card (Address (fun i => J x (sel x i).val))) := by
  let emb : ∀ x, Fin (d x) ↪ Fin (m x) := fun x =>
    ⟨fun i => (sel x i).val,fun i j hij => (sel x).injective (Subtype.ext hij)⟩
  have hd : ∀ x, d x ≤ m x := fun x => by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (emb x) (emb x).injective)
  have sd : Short Γ.toFrame d := h.short.mono hd
  have h' := h.selected (Link.refl Γ) cd sd (fun x i => (sel x i).val) cs
  exact h'.volumeCalc (fun x i => ha x (sel x i).val) (selectedVolume_wide ha emb hw)

end BSV2.RAM.Gen.ListedGrid