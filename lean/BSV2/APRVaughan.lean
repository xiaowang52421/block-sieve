import BSV2.APRMany
import BSV2.APR
import BSV2.LunaSpaceAPROverrun
import BSV2.LunaReachAPRMean

/-! The sharper size bound in the article follows from the primitive-character mean value theorem together with the one-sided character estimate. No exceptional conductor is excluded by assumption. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

open Supply BombieriVinogradov.VaughanMeanValue

theorem one_sided : OneSided := by
  obtain ⟨c,a,C,d⟩ := BombieriVinogradov.SiegelWalfisz.characterChebyshevExceptional
  exact one_sided_of_data d

theorem sharp_supply_of_mean (hm : MeanBound) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 0<L ∧ n.sqrt^4 < allPrimes L ∧
      L+1 ≤ 2^(14*span (ell n)) :=
  short_supply_of_overrun hm one_sided fun _ _ _ => overrun_le

theorem sharp_supply_of_vaughan (h : VaughanMeanValueStatement) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 0<L ∧ n.sqrt^4 < allPrimes L ∧
      L+1 ≤ 2^(14*span (ell n)) :=
  sharp_supply_of_mean (mean_of_vaughan h)

end

end BSV2.Primes
