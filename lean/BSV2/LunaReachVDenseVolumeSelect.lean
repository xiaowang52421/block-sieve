import BSV2.LunaReachVDenseVolume

/-! Restricting a grid to an injectively selected collection of axes. -/
namespace BSV2.RAM.Gen
open BSV2.Appendix.Gen.Emit SparseCount Finset

theorem selectedVolume_le {m d : ℕ} {I : Fin m → Type} [∀ i, Fintype (I i)]
    (ha : ∀ i, 0 < Fintype.card (I i)) (sel : Fin d ↪ Fin m) :
    Fintype.card (Address (fun j => I (sel j))) ≤ Fintype.card (Address I) := by
  rw [← Radix.size_eq,← Radix.size_eq]
  change (∏ j : Fin d, Fintype.card (I (sel j))) ≤ ∏ i : Fin m, Fintype.card (I i)
  calc
    _ = ∏ i ∈ (univ : Finset (Fin d)).map sel, Fintype.card (I i) := by rw [prod_map]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (subset_univ _) (fun i _ _ => ha i)

theorem selectedVolume_wide {A : Type} {Γ : Scope A} {m d : A → ℕ}
    {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
    (ha : ∀ x i, 0 < Fintype.card (I x i))
    (sel : ∀ x, Fin (d x) ↪ Fin (m x))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    Wide Γ.toFrame (fun x => Fintype.card (Address (fun j => I x (sel x j)))) :=
  hw.mono fun x => selectedVolume_le (ha x) (sel x)

end BSV2.RAM.Gen
