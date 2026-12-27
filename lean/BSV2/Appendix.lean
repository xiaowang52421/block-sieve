import BSV2.AppendixRate

/-!
Appendix A, main gate bound. No Fourier upper-bound conjecture is an input.
The separate generation budget is discussed in the accompanying notes.
-/
namespace BSV2.Appendix
variable {K : Type} [CommRing K] {p l ν j : ℕ} [Fact p.Prime] [Fact l.Prime] {α : ℝ}

theorem stage_for (hα : (1:ℝ)/2 < α) : ∃ j : ℕ, 1 ≤ j ∧ theta j ≤ α := by
  have he : 0 < α - 1/2 := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(α-1/2))
  refine ⟨j+1,Nat.succ_pos _,?_⟩
  have h1 := (div_lt_iff₀ he).mp hj
  have h2 : 1/(2*((j+1:ℕ):ℝ)) ≤ α-1/2 := by
    rw [div_le_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    nlinarith only [h1,he]
  unfold theta
  linarith

theorem cheap_stage (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (hj : 1 ≤ j) :
    Cheap l F.root (theta j) := by
  obtain ⟨_,_,_,hA,hW,hs,hr⟩ := rule_saves F B hl hpl j
  exact hr.cheap (by omega) hA hW hj hs le_rfl

theorem cheap (F : Phase K l) (B : LocalData K p ν)
    (hl : l=2 ∨ l=3) (hpl : p.Coprime l) (hα : (1:ℝ)/2 < α) :
    Cheap l F.root α := by
  obtain ⟨j,hj,hθ⟩ := stage_for hα
  obtain ⟨_,_,_,hA,hW,hs,hr⟩ := rule_saves F B hl hpl j
  exact hr.cheap (by omega) hA hW hj hs hθ

end BSV2.Appendix
