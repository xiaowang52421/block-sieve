import BSV2.APRExceptional
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.FaithfulChoice
import BombieriVinogradov.Proof.SiegelWalfisz.CharacterEstimate.UniformData

/-! Direct specialization of the uniform exceptional-character estimate.
The choice records whether the exceptional zero exists, without imposing
any extra zero-free hypothesis. -/
namespace BSV2.Primes
open BombieriVinogradov.SiegelWalfisz

theorem one_sided_of_data {c a C : ℝ} (D : CharacterEstimateData c a C) : OneSided := by
  refine ⟨a,C,D.a_pos,D.C_pos,?_⟩
  intro W _ χ hχ X hx hw
  obtain ⟨e,he⟩ := exists_faithfulExceptionalChoice c χ
  exact drop_exceptional he (D.estimate hχ hx hw e he)

theorem prime_supply_of_data (h : ∃ c a C : ℝ, CharacterEstimateData c a C) :
    Cost.PrimeSupply := by
  obtain ⟨_,_,_,d⟩ := h
  exact prime_supply_of_estimate (one_sided_of_data d)

end BSV2.Primes
