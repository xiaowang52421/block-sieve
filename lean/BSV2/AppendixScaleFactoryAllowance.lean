import BSV2.AppendixScaleFactoryGrowth
import BSV2.AppendixCubeCoefficients

/-! The layer budget absorbs a fixed polynomial number of synchronous
ticks and the true extension degree. No bound by a power of H is used. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

def price (b : ℕ) := (82+constCoeff b)*8^32+372

theorem degree_bits (hu : U≤2^(7*ell m^3)) : ShortCost.bits U≤8*ell m^3 := by
  have hx := Nat.log_mono_right (b:=2) hu
  rw [Nat.log_pow (by decide)] at hx
  have hp := Nat.pow_pos (n:=3) (ell_pos m)
  unfold ShortCost.bits
  omega

theorem absorb_price {x y z a e : ℕ} (hx : x≤a*z) (hy : y≤z) (hz : 0<z)
    (hc : (a+372)*z≤e) : max (x+80) (y+291)≤e := by
  rw [Nat.add_mul] at hc
  omega

theorem rate_allowance (hu : U≤2^(7*ell m^3)) (he : price b≤ell m) :
    adjustedRate b U (ell m^2)≤ell m^97 := by
  apply absorb_price (a:=(82+constCoeff b)*8^32) (z:=ell m^96)
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h := Nat.pow_le_pow_left (degree_bits hu) 32
    rw [mul_pow,← pow_mul] at h
    exact h
  · exact ell_power _ (by decide)
  · exact Nat.pow_pos (ell_pos m)
  · exact (Nat.mul_le_mul_right _ he).trans_eq (pow_succ' _ 96).symm

theorem layer_allowance (hu : U≤2^(7*ell m^3)) (he : price b≤ell m)
    (hn : n≤ell m^d) :
    max 112 (n*adjustedRate b U (ell m^2))≤ell m^(d+97) := by
  have h := ell_linear m (show 1≤d+97 by omega)
  refine max_le (by unfold price at he;omega) ?_
  rw [pow_add]
  exact Nat.mul_le_mul hn (rate_allowance hu he)

def allPrices (b : ℕ) := (univ : Finset (Part b)).sup fun i => price i.modulus

theorem all_allowance (b : ℕ) : ∀ᶠ m in atTop, ∀ i : Part b,
    ∀ U ≤ 2^(7*ell m^3), ∀ d, ∀ n ≤ ell m^d,
      max 112 (n*adjustedRate i.modulus U (ell m^2))≤ell m^(d+97) := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (allPrices b))] with m he
  intro i U hu d n hn
  exact layer_allowance hu ((le_sup (f:=fun i : Part b => price i.modulus)
    (mem_univ i)).trans he) hn

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

