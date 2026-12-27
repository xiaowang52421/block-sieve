import BSV2.APRVaughan
import BombieriVinogradov.Assembly.VaughanMeanValue.RealEndpoint.Main

/-! The explicit smooth-prime bound used for the short search in the article. Both analytic inputs are imported theorems, including the exceptional-character case. -/
namespace BSV2.Primes
open Filter Cost Supply

theorem mean_bound : MeanBound :=
  mean_of_vaughan BombieriVinogradov.VaughanMeanValue.vaughanMeanValue

theorem sharp_supply :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 0<L ∧ n.sqrt^4 < allPrimes L ∧
      L+1 ≤ 2^(14*span (ell n)) :=
  sharp_supply_of_mean mean_bound

end BSV2.Primes
