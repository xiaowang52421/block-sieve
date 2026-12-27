import BSV2.IdleWire

namespace BSV2.Kernel
open Matrix Finset Appendix
variable {R X : Type} [CommRing R] [Fintype X] {t : ℕ} {α : ℝ}

theorem subset_cost {A : Matrix X X R} (s : Finset (Fin t)) {u : ℕ}
    (h : Feasible (power A s.card).mulVec u) : Feasible (onSubset A s).mulVec u := by
  let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let v : (↥s → X) ≃ Columns s.card X := Equiv.arrowCongr e (Equiv.refl X)
  have he : (power A s.card).submatrix v v = onSubset A s := by
    ext y x
    rw [submatrix_apply,power_apply,← Equiv.prod_comp e]
    simp only [v,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
    rfl
  rw [← he]
  exact ((h.input v.symm).post v).congr (fun x y => congrFun
    (submatrix_mulVec_equiv _ x _ _).symm y)

theorem pad_stack (A : Matrix X X R) (w : Finset (Fin t) → ℕ)
    (h : ∀ s, Feasible (onSubset A s).mulVec (w s)) :
    Feasible (power (padded A) t).mulVec (∑ s, w s) := by
  let g (s : Finset (Fin t)) (v : Columns t (Option X) → R) :=
    (onSubset A s).mulVec (v ∘ spread s)
  have hg := Feasible.stack (A:=fun s : Finset (Fin t) => ↥s → X) g w
    (fun s => (h s).input (spread s))
  apply (hg.post (flattenEquiv t X).symm).congr
  intro x y
  obtain ⟨⟨s,y⟩,rfl⟩ := (flattenEquiv t X).surjective y
  rw [Equiv.symm_apply_apply]
  exact (padded_row A s y x).symm

theorem volume_pad (X : Type) [Fintype X] (t : ℕ) :
    (∑ s : Finset (Fin t), (Fintype.card X:ℝ)^s.card) = (Fintype.card (Option X):ℝ)^t := by
  have he := Fintype.card_congr (flattenEquiv t X)
  simp only [Patterns,Fintype.card_sigma,Fintype.card_fun,Fintype.card_coe,Columns,
    Fintype.card_fin] at he
  exact_mod_cast he

theorem Efficient.pad (hα : 0 ≤ α) {A : Matrix X X R} (ha : Efficient α A) :
    Efficient α (padded A) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨C,hC,fun t => ?_⟩
  choose w hw hcost using (fun s : Finset (Fin t) => h s.card)
  refine ⟨_,pad_stack A w (fun s => subset_cost s (hw s)),?_⟩
  rw [Nat.cast_sum, ← volume_pad,mul_sum,sum_mul]
  apply sum_le_sum
  intro s _
  have hs : s.card ≤ t := (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply (hcost s).trans
  gcongr

end BSV2.Kernel
