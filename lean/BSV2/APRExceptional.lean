import BSV2.APRSupply
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions

/-! No exclusion of exceptional zeros. The selected term is a nonnegative
real number, so the stated plus sign gives an upper bound on the real
part of the uncorrected sum. -/
namespace BSV2.Primes
open BombieriVinogradov.SiegelWalfisz
open Real
variable {N X : ℕ} [NeZero N] {χ : Char N} {c : ℝ}

omit [NeZero N] in
theorem twisted_eq (χ : Char N) (X : ℕ) :
    twisted X χ = (characterChebyshevSum X χ).re := by
  simp [twisted,characterChebyshevSum,
    BombieriVinogradov.VaughanMeanValue.psiCharacterSum,Complex.re_sum]

theorem exceptional_nonneg {e : Option ℂ} (he : IsExceptionalZeroChoice c χ e) (X : ℕ) :
    0 ≤ (exceptionalZeroContribution X e).re := by
  cases e with
  | none => simp [exceptionalZeroContribution]
  | some β =>
    change IsExceptionalZero c χ β at he
    have hb : (β.re:ℂ) = β := Complex.ext (by simp) (by simp [he.2.1])
    have hp := he.2.2.1
    rw [exceptionalZeroContribution,← hb,← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg X),← Complex.ofReal_div,Complex.ofReal_re]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp.le

theorem drop_exceptional {e : Option ℂ} (he : IsExceptionalZeroChoice c χ e)
    {E : ℝ} (hu : ‖characterChebyshevSum X χ + exceptionalZeroContribution X e‖ ≤ E) :
    twisted X χ ≤ E := by
  rw [twisted_eq]
  apply le_trans _ ((Complex.re_le_norm _).trans hu)
  rw [Complex.add_re]
  exact le_add_of_nonneg_right (exceptional_nonneg he X)

end BSV2.Primes
