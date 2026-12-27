import BSV2.LunaMovesDigits
import BSV2.SparseCountCodes

/-! A monomial layer admits precisely the empty choice. -/
namespace BSV2.SparseCount

theorem sectionDecode_none {G β : ℕ} (k : Fin ((G+1)^β)) :
    codeDecode k = (fun _ => none) ↔ k.val=0 := by
  have hz : (codeIndexEquiv G β (fun _ => none)).val = 0 := by
    rw [codeIndex_val]
    simp [← finSuccEquiv_zero]
  constructor
  · intro h
    have he := congrArg (codeIndexEquiv G β) h
    rw [codeIndex_decode] at he
    exact (congrArg Fin.val he).trans hz
  · intro h
    apply (codeIndexEquiv G β).injective
    rw [codeIndex_decode]
    exact Fin.ext (h.trans hz.symm)

theorem sectionMono_choices {G β : ℕ} {I : Fin G → Type}
    [∀ i, DecidableEq (I i)] (P : Layer I) (hs : P.shear=false)
    (x : Address I) (c : Code G β) :
    c ∈ choices P β x ↔ c = (fun _ => none) := by
  constructor
  · intro hc
    have h := (mem_choices.mp hc).2
    simpa only [canonical,hs,Bool.false_eq_true,ite_false] using h.symm
  · intro hc
    subst c
    apply mem_choices.mpr
    have hn : next P x (fun _ : Fin β => none) = P.mono x := by
      simp [next,hs]
    refine ⟨?_,?_⟩
    · rw [hn]
      exact ⟨Layer.mono_normal hs _ _, (Layer.mono_link hs _ _).mpr rfl,
        Layer.mono_normal hs _ _⟩
    · simp only [canonical,hs,Bool.false_eq_true,ite_false]

theorem sectionMono_choiceIndex {G β : ℕ} {I : Fin G → Type}
    [∀ i, DecidableEq (I i)] (P : Layer I) (hs : P.shear=false)
    (x : Address I) (k : Fin ((G+1)^β)) :
    codeDecode k ∈ choices P β x ↔ k.val=0 :=
  (sectionMono_choices P hs x (codeDecode k)).trans (sectionDecode_none k)

end BSV2.SparseCount

