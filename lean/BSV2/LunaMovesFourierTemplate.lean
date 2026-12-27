import BSV2.AppendixFiniteScript
import BSV2.AppendixGenerate

/-! A fixed valid template from the finite local-ring construction. -/
namespace BSV2.Appendix.Gen
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K] {l p ν : ℕ}
  [Fact l.Prime] [Fact p.Prime]

omit [DecidableEq K] in
theorem valid_template_exists (F : Phase K l) (D : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hp : p.Coprime l) (j : ℕ) :
    ∃ T : Template K l, Valid F j T := by
  obtain ⟨A,W,σ,hA,hW,hs,h⟩ := script_exists F D hl hp j
  obtain ⟨P,hp',he⟩ := h
  have hv : Implements F P (chars F (Fin A)) := he
  refine ⟨⟨A,W,P⟩,hA,hW,?_,test_complete hv⟩
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hp') _).trans hs

theorem cheap_of_local (F : Phase K l) (D : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hp : p.Coprime l) {α : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (ha : theta j ≤ α) : Cheap l F.root α := by
  obtain ⟨T,hT⟩ := valid_template_exists F D hl hp j
  refine ⟨fun k => (tensorTable F T hT.1 hT.2.1 k).count,?_,?_⟩
  · intro k
    exact (generated (by rcases hl with h|h <;> omega) hj hT ha k).1.feasible
  · exact ⟨(coefficient l T:ℝ),by positivity,fun k =>
      (generated (by rcases hl with h|h <;> omega) hj hT ha k).2⟩

end BSV2.Appendix.Gen

