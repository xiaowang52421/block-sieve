import BSV2.LocalChecks
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Explicit boundary estimates, Part I.  The two finite sets are precisely the
short window of products and the initial interval used by the exterior algorithm.
All sums in the word ledgers count these sets, without a distribution hypothesis.
-/

namespace BSV2.Boundary

open Finset

/-- Union of the short window with the small products for the external regions. -/
def V (n m W : ℕ) : Finset ℕ := Ioc (n-W) n ∪ Icc 1 m

/-- Number of divisors, defined on the actual finite set (including its convention at zero). -/
def tau (v : ℕ) : ℕ := v.divisors.card

/-- A completed prime-power prefix in increasing prime order. -/
def prefixProd (v p : ℕ) : ℕ :=
  ∏ q ∈ v.primeFactors with q ≤ p, q ^ (v.factorization q)

def tailDivisors (v p : ℕ) : Finset ℕ := (v / prefixProd v p).divisors

/-- Precisely those requests which have to be split at the last prime of a prefix. -/
def crossings (m v p : ℕ) : Finset ℕ :=
  (tailDivisors v p).filter (fun c => c ≤ m ∧ m < c * prefixProd v p)

/-- A real harmonic sum used only in the cost analysis. -/
noncomputable def harmonic (u : ℕ) : ℝ := ∑ i ∈ Icc 1 u, 1 / (i : ℝ)

/-- Number of multiples in the union, which is at most the sum of the two counts. -/
def counts (n m W d : ℕ) : ℕ := ((V n m W).filter (d ∣ ·)).card

variable {n m W H ell d v : ℕ}

theorem v_pos (hv : v ∈ V n m W) : 0 < v := by
  simp only [V, mem_union, mem_Ioc, mem_Icc] at hv
  omega

theorem v_le (hm : m = n.sqrt) (hv : v ∈ V n m W) : v ≤ n := by
  have h := Nat.sqrt_le_self n
  simp only [V, mem_union, mem_Ioc, mem_Icc] at hv
  omega

theorem v_below_square (hm : m = n.sqrt) (hv : v ∈ V n m W) :
    v < (m+1) * (m+1) := by
  apply lt_of_le_of_lt (v_le hm hv)
  rw [hm]
  exact Nat.lt_succ_sqrt _

theorem V_card_le (hw : m ≤ W) : (V n m W).card ≤ 2*W := by
  unfold V
  apply le_trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.card_Icc]
  omega

theorem interval_multiple_card (a n d : ℕ) (ha : a ≤ n) :
    ((Ioc a n).filter (d ∣ ·)).card = n/d - a/d := by
  have h : (Ioc a n).filter (d ∣ ·) =
      (Ioc 0 n).filter (d ∣ ·) \ (Ioc 0 a).filter (d ∣ ·) := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_Ioc]
    omega
  rw [h, card_sdiff_of_subset (filter_subset_filter _ (Ioc_subset_Ioc_right ha)),
      Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]

theorem counts_le (n m W : ℕ) (hd : 0 < d) :
    counts n m W d ≤ W/d + 1 + m/d := by
  have heq : Icc 1 m = Ioc 0 m := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold counts V
  rw [heq, filter_union]
  apply le_trans (card_union_le _ _)
  rw [interval_multiple_card _ _ _ (Nat.sub_le ..), Nat.Ioc_filter_dvd_card_eq_div]
  refine Nat.add_le_add_right ?_ _
  have h : n/d ≤ ((n-W)+W)/d := Nat.div_le_div_right (by omega)
  rw [Nat.add_div hd] at h
  have h0 := Nat.zero_le (W/d)
  split at h <;> omega

theorem counts_mul_le (n : ℕ) (hw : m ≤ W) (hd : 0 < d) (hdm : d ≤ m) :
    counts n m W d * d ≤ 3 * W := by
  have h := Nat.mul_le_mul_right d (counts_le n m W hd)
  rw [Nat.add_mul, Nat.add_mul, one_mul] at h
  have h1 := Nat.div_mul_le_self W d
  have h2 := Nat.div_mul_le_self m d
  omega

theorem counts_cast_le (n : ℕ) (hw : m ≤ W) (hd : 0 < d) (hdm : d ≤ m) :
    (counts n m W d : ℝ) ≤ 3 * W / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).2
  exact_mod_cast counts_mul_le n hw hd hdm

theorem power_height (hH : H = Nat.log 2 m + 1) : m < 2^H := by
  rw [hH]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem log_height (hell : ell = Nat.clog 2 H + 1) : H < 2^ell := by
  rw [hell, Nat.pow_succ]
  have hh := Nat.le_pow_clog (by decide : 1 < 2) H
  have hp : 0 < 2 ^ Nat.clog 2 H := by positivity
  omega

theorem dyadic_recip_sum {a : ℕ} (h : 0 < a) :
    (1:ℝ) / 2 ≤ ∑ i ∈ Ico a (2*a), 1 / (i:ℝ) ∧
    (∑ i ∈ Ico a (2*a), 1 / (i:ℝ)) ≤ 1 := by
  have hcard : (Ico a (2*a)).card = a := by rw [Nat.card_Ico]; omega
  have ha : (0:ℝ) < a := by exact_mod_cast h
  constructor
  · calc
      (1:ℝ) / 2 = ∑ _i ∈ Ico a (2*a), 1 / ((2*a:ℕ):ℝ) := by
        rw [sum_const, hcard, nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := sum_le_sum fun i hi =>
        one_div_le_one_div_of_le (by exact_mod_cast (lt_of_lt_of_le h (mem_Ico.mp hi).1))
          (by exact_mod_cast (mem_Ico.mp hi).2.le)
  · calc
      _ ≤ ∑ _i ∈ Ico a (2*a), 1 / (a:ℝ) :=
        sum_le_sum fun i hi => one_div_le_one_div_of_le ha (by exact_mod_cast (mem_Ico.mp hi).1)
      _ = 1 := by
        rw [sum_const, hcard, nsmul_eq_mul]
        field_simp

theorem scaled_harmonic {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (k:ℝ) / 2 ≤ ∑ i ∈ Ico a (a*2^k), 1 / (i:ℝ) ∧
    (∑ i ∈ Ico a (a*2^k), 1 / (i:ℝ)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (pow_pos (by decide) _)
    have hu : a * 2 ^ k ≤ 2 * (a * 2 ^ k) := by omega
    rw [show a*2^(k+1) = 2*(a*2^k) by ring, ← sum_Ico_consecutive _ hl hu]
    have hs := dyadic_recip_sum (lt_of_lt_of_le ha hl)
    push_cast
    constructor <;> linarith

theorem harmonic_le_of_lt_pow (hm : m < 2^H) : harmonic m ≤ H := by
  have hs : Icc 1 m ⊆ Ico 1 (2^H) := by
    intro i hi
    exact mem_Ico.mpr ⟨(mem_Icc.mp hi).1, lt_of_le_of_lt (mem_Icc.mp hi).2 hm⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) ?_
  · intros; positivity
  · simpa using (scaled_harmonic (a:=1) (by decide) H).2

theorem harmonic_dyadic_lower (k : ℕ) : (k : ℝ) / 2 ≤ harmonic (2^k) := by
  have hs : Ico 1 (2^k) ⊆ Icc 1 (2^k) := by
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le⟩
  unfold harmonic
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  simpa using (scaled_harmonic (a:=1) (by decide) k).1

end BSV2.Boundary
