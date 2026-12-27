import BSV2.APRTransfer
import BombieriVinogradov.Assembly.SiegelWalfisz.CharacterEstimate.ExceptionalMain

/-! The original smooth-prime supply, with no analytic premise. -/
namespace BSV2.Cost

theorem prime_supply : PrimeSupply :=
  Primes.prime_supply_of_data BombieriVinogradov.SiegelWalfisz.characterChebyshevExceptional

end BSV2.Cost
