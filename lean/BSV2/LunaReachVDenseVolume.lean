import BSV2.LunaReachWeight

/-! Compute the grid volume by multiplying one arity at a time. -/
namespace BSV2.RAM.Gen
open BSV2.Appendix.Gen.Emit SparseCount Finset
variable {A : Type} {Γ : Scope A} {m : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}

theorem Atlas.volumeCalc (h : Atlas Γ U)
    (ha : ∀ x i, 0 < Fintype.card (I x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (I x)))) :
    Calc Γ (fun x => Fintype.card (Address (I x))) := by
  let F (x : A) (s : ℕ) := ∏ i ∈ (univ : Finset (Fin (m x))).filter (fun j => j.val < s),
    Fintype.card (I x i)
  have hb (x : A) (s : ℕ) : F x s ≤ Fintype.card (Address (I x)) := by
    rw [← Radix.size_eq]
    exact prod_le_prod_of_subset_of_one_le (filter_subset ..) (fun i _ _ => ha x i)
  have c : Calc Γ (fun x => F x (m x)) := by
    apply h.count.loop (F:=F) h.short hw (fun x s _ => hb x s)
    · exact (Calc.const 1).congr fun x => by simp [F]
    intro B Δ f t s cs hs acc
    let j (z : B) : Fin (m (f z)) := ⟨s z,hs z⟩
    have cj : Calc Δ (fun z => (j z).val) := cs
    apply (acc.mul (h.arity t (j:=j) cj).1).congr
    intro z
    have he : (univ : Finset (Fin (m (f z)))).filter (fun q => q.val < s z+1) =
        insert (j z) (univ.filter (fun q : Fin (m (f z)) => q.val < s z)) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      dsimp only [j]
      omega
    have hn : j z ∉ (univ : Finset (Fin (m (f z)))).filter (fun q => q.val < s z) := by
      simp [j]
    dsimp only [F]
    rw [he,prod_insert hn]
    exact mul_comm ..
  apply c.congr
  intro x
  have he : (univ : Finset (Fin (m x))).filter (fun i => i.val < m x) = univ := by
    ext i
    simp
  dsimp only [F]
  rw [he,← Radix.size_eq]

end BSV2.RAM.Gen

