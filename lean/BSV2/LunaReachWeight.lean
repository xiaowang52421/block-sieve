import BSV2.GenGridNumber

/-! Calculate a mixed-radix weight by multiplying only the preceding axes. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

theorem Atlas.radixWeight (h : Atlas Γ U)
    (ha : ∀ x i, 0 < Fintype.card (I x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x))))
    (j : ∀ x, Fin (m x)) (cj : Calc Γ (fun x => (j x).val)) :
    Calc Γ (fun x => Radix.weight (Radix.sizes (I x)) (j x)) := by
  let F (x : A) (s : ℕ) := ∏ l ∈ (univ : Finset (Fin (m x))).filter (fun l => l.val < s),
    Fintype.card (I x l)
  have hb (x : A) (s : ℕ) : F x s ≤ Fintype.card (Address (I x)) := by
    rw [← Radix.size_eq]
    exact prod_le_prod_of_subset_of_one_le (filter_subset ..) (fun l _ _ => ha x l)
  have hc : Calc Γ (fun x => F x (j x).val) := by
    apply cj.loop (F:=F) (h.short.mono fun x => (j x).isLt.le) hw
      (fun x s _ => hb x s)
    · exact (Calc.const 1).congr fun x => by simp [F]
    intro B Δ f t s cs hs acc
    let l (z : B) : Fin (m (f z)) := ⟨s z, (hs z).trans (j (f z)).isLt⟩
    have cl : Calc Δ (fun z => (l z).val) := cs
    apply (acc.mul (h.arity t (j:=l) cl).1).congr
    intro z
    have he : (univ : Finset (Fin (m (f z)))).filter (fun q => q.val < s z+1) =
        insert (l z) (univ.filter (fun q : Fin (m (f z)) => q.val < s z)) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      dsimp only [l]
      omega
    have hn : l z ∉ (univ : Finset (Fin (m (f z)))).filter (fun q => q.val < s z) := by
      simp [l]
    dsimp only [F]
    rw [he,prod_insert hn]
    exact mul_comm ..
  apply hc.congr
  intro x
  unfold F
  rw [Radix.weight_eq,← prod_filter]
  rfl

end BSV2.RAM.Gen

