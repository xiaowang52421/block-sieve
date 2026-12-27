import BSV2.LunaRateVDenseBudgetCalc

/-! Pages depend only on the published bank prefix. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear

open BSV2.RAM
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {t K : ℕ} {w w' : Mem}

theorem Pages.agree (h : U.Pages t K w)
    (he : ∀ j < t+U.bankWords K, w' j = w j) : U.Pages t K w' := by
  intro k hk
  have hp := h k hk
  refine ⟨hp.fit,?_⟩
  intro i hi
  have hl := (interval t U.factor hk).2
  have hh := page_le U.factor k
  have hj : address t U.factor K k+i < t+U.bankWords K := by
    unfold bankWords
    omega
  exact (he _ hj).trans (hp.cells i hi)

end BSV2.Appendix.Gen.Emit.Bank.UniformShear
