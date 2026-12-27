import BSV2.APRCounting
import Mathlib.Data.Nat.Squarefree

/-! Small squarefree moduli with exponentially many divisors. The choice
uses the elementary lower bound on the prime-counting function. -/
namespace BSV2.Primes
open Real Finset Filter Cost

def bits (t : ℕ) := Nat.log 2 t + 1
def span (t : ℕ) := 8*t*bits t

theorem bit_pos (t : ℕ) : 0 < bits t := Nat.succ_pos _

theorem bit_upper (t : ℕ) : t < 2^bits t :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem bits_top : Tendsto bits atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^k)] with t ht
  by_contra! h
  exact (bit_upper t).not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans ht)

theorem span_lower (t : ℕ) : t ≤ span t := by
  exact (Nat.le_mul_of_pos_left t (by decide : 0 < 8)).trans
    (Nat.le_mul_of_pos_right _ (bit_pos t))

theorem enough_small :
    ∀ᶠ t : ℕ in atTop, 4*t ≤ (Nat.primesLE (2^(2*bits t))).card := by
  filter_upwards [bits_top.eventually (power_absorb_nat 8 1)] with t ht
  rw [pow_one] at ht
  have ha : 4*t*(2*bits t) ≤ 2^(2*bits t) := by
    rw [two_mul,pow_add]
    convert Nat.mul_le_mul (bit_upper t).le ht using 1
    ring
  have hy : 4 ≤ 2^(2*bits t) := by
    have hb := bit_pos t
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*bits t by omega)
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : ((4*t:ℕ):ℝ) ≤ Nat.primeCounting (2^(2*bits t)) := by
    apply le_trans _ (Chebyshev.pi_ge_of_four_le hy)
    apply (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < 2^(2*bits t) by omega)))).mpr
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    exact_mod_cast ha
  exact_mod_cast h

theorem divisors_lower {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    2^P.card ≤ (∏ p ∈ P, p).divisors.card := by
  have hpos : 0 < ∏ p ∈ P, p := prod_pos (fun p h => (hp p h).pos)
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs),hpos.ne'⟩
  · intro s hs r hr he
    have h := congrArg Nat.primeFactors he
    change (∏ p ∈ s, p).primeFactors = (∏ p ∈ r, p).primeFactors at h
    rwa [Nat.primeFactors_prod (fun p h => hp p (mem_powerset.mp hs h)),
      Nat.primeFactors_prod (fun p h => hp p (mem_powerset.mp hr h))] at h

theorem many_divisors :
    ∀ᶠ t : ℕ in atTop, ∃ W : ℕ, Squarefree W ∧ W ≤ 2^span t ∧
      2^(4*t) ≤ W.divisors.card := by
  filter_upwards [enough_small] with t ht
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq ht
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp (hP h)).2
  refine ⟨∏ p ∈ P, p,?_,?_,hc ▸ divisors_lower hp⟩
  · have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod hp] at h
  · calc
      _ ≤ ∏ _p ∈ P, 2^(2*bits t) := prod_le_prod fun p h => (Nat.mem_primesLE.mp (hP h)).1
      _ = _ := by rw [prod_const,hc,← pow_mul,span]; congr 1; ring

theorem bits_small (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, C * bits t ^ 2 ≤ t := by
  filter_upwards [bits_top.eventually (power_absorb_nat (2*C) 2),
    eventually_ge_atTop 1] with t ht hpos
  have h : 2^bits t ≤ 2*t := by
    rw [bits,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.ne_of_gt hpos))
  rw [mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left (ht.trans h) (by decide)

theorem exponent_fits (K : ℕ) (hk : 1 ≤ K) :
    ∀ᶠ t : ℕ in atTop, 2*(K*span t)^2 + span t + 1 ≤ t^3 := by
  filter_upwards [bits_small (256*K^2),eventually_ge_atTop 1] with t h ht
  have hs := ht.trans (span_lower t)
  have hq : span t + 1 ≤ 2*(K*span t)^2 := by
    have h1 := Nat.le_mul_of_pos_left (span t) hk
    have h2 : K*span t ≤ (K*span t)^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (hs.trans h1)
    omega
  calc
    _ ≤ 4 * (K*span t)^2 := by omega
    _ = t^2*(256*K^2*bits t^2) := by unfold span; ring
    _ ≤ t^2*t := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end BSV2.Primes
