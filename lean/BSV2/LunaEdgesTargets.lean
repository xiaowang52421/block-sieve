import BSV2.LunaEdgesIndex
import BSV2.Normal

/-! The destinations reached by the numerical edge scan. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {G β N : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def edgeTargets (E : Address I ≃ Fin N) (P : Layer I) (β : ℕ)
    (S : Finset (Address I)) : Finset (Address I) :=
  ((univ : Finset (Fin N)).filter fun a => E.symm a ∈ S).biUnion fun a =>
    ((univ : Finset (Fin ((G+1)^β))).filter fun d =>
      codeDecode d ∈ choices P β (E.symm a)).image
        (fun d => next P (E.symm a) (codeDecode d))

theorem edgeTargets_eq (E : Address I ≃ Fin N) (P : Layer I)
    (S : Finset (Address I)) : edgeTargets E P β S = advance P β S := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hy
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    apply mem_biUnion.mpr
    refine ⟨E.symm a,(mem_filter.mp ha).2,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← he]
    exact (mem_choices.mp (mem_filter.mp hd).2).1
  · intro hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    have hg := (mem_filter.mp hy).2
    obtain ⟨c,hc,he⟩ := (choice_unique hg).exists
    refine mem_biUnion.mpr ⟨E x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa using hx
    · refine mem_image.mpr ⟨codeIndexEquiv G β c,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [Equiv.symm_apply_apply,codeDecode_index] using hc
      · simpa only [Equiv.symm_apply_apply,codeDecode_index] using he

end BSV2.Row

