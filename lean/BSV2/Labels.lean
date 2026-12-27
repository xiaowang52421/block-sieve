import BSV2.Outside
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import BSV2.LocalChecks

/-! One-sided fixed point labels. Reals occur only in the specification. -/
namespace BSV2
open Finset
variable {n S v x y t : ℕ}

def cutoff (n S : ℕ) := 2 * H n * S

structure Labels (n S : ℕ) where
  A : ℕ → ℕ
  C : ℕ → ℕ
  small : 32 ≤ S
  large : S ≤ n.sqrt
  errA : ∀ x ∈ initial n.sqrt,
    S * Real.logb 2 x ≤ A x ∧ (A x : ℝ) ≤ S * Real.logb 2 x + 2
  errC : ∀ t ∈ initial n.sqrt,
    (cutoff n S : ℝ) + S * (Real.logb 2 t - Real.logb 2 n) ≤ C t ∧
    (C t : ℝ) ≤ (cutoff n S : ℝ) + S * (Real.logb 2 t - Real.logb 2 n) + 2

theorem width_bounds (hs : 0 < S) (hu : S ≤ n) :
    8*n ≤ width n S * S ∧ width n S * S ≤ 9*n := by
  unfold width
  have h := Nat.lt_mul_div_succ (8*n + S - 1) hs
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S] at h
  have h' := Nat.div_mul_le_self (8*n + S - 1) S
  omega

theorem width_ge (hs : 0 < S) (hu : S ≤ n.sqrt) : n.sqrt ≤ width n S := by
  have hn : n.sqrt ≤ n := Nat.sqrt_le_self _
  have h := (width_bounds hs (hu.trans hn)).1
  exact Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_left _ hu).trans (Nat.sqrt_le n)).trans (by omega : n ≤ width n S * S)) hs

theorem ln_two_lower : (1 : ℝ)/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

theorem ln_two_upper : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

theorem log2pow (k : ℕ) : Real.logb 2 ((2:ℝ)^k) = k := by
  rw [Real.logb_pow, Real.logb, div_self (by linarith [ln_two_lower] : Real.log 2 ≠ 0), mul_one]

theorem size_lower (hn : 0 < n) :
    (H n : ℝ) - 1 ≤ Real.logb 2 n.sqrt := by
  have h : (2:ℝ) ^ Nat.log 2 n.sqrt ≤ (n.sqrt:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.sqrt_pos.mpr hn).ne'
  have a := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num) (by positivity) h
  rw [log2pow] at a
  simp only [H, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact a

theorem size_upper (hn : 0 < n) :
    Real.logb 2 n.sqrt < H n := by
  have hp := Nat.sqrt_pos.mpr hn
  have h : (n.sqrt:ℝ) < (2:ℝ) ^ H n := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.sqrt
  have a := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (by positivity) h
  rwa [log2pow] at a

theorem log_n_bounds (hn : 0 < n) :
    2*Real.logb 2 n.sqrt ≤ Real.logb 2 n ∧ Real.logb 2 n < 2*(H n:ℝ) := by
  have hp := Nat.sqrt_pos.mpr hn
  have h : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have a := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity)] at a
  have hn' : n < 2 ^ H n * 2 ^ H n :=
    (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) _)
      (Nat.lt_pow_succ_log_self (by decide) _))
  have b := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num)
    (by positivity) (show (n:ℝ) < (2:ℝ) ^ H n * 2 ^ H n by exact_mod_cast hn')
  rw [Real.logb_mul (by positivity) (by positivity), log2pow] at b
  constructor <;> linarith

/-- A contribution well below the correction interval cannot be missed. -/
theorem below_window (hs : 0 < S) (hu : S ≤ n) (hv : 0 < v) (hle : v ≤ n-width n S) :
    (S:ℝ) * Real.logb 2 ((v:ℝ)/n) + 6 ≤ 0 := by
  have hn := hs.trans_le hu
  have hv' : v + width n S ≤ n := by omega
  have her := Nat.mul_le_mul_right S hv'
  rw [Nat.add_mul] at her
  have hm := (width_bounds hs hu).1
  have hmn : (v:ℝ)*S + 8*n ≤ n*S := by
    exact_mod_cast (show v*S + 8*n ≤ n*S by omega)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (v:ℝ)/n by positivity)
  have h2 : (S:ℝ) * ((v:ℝ)/n - 1) ≤ -8 := by
    field_simp
    linarith
  unfold Real.logb
  rw [← mul_div_assoc, ← le_neg_iff_add_nonpos_right, div_le_iff₀ (by linarith [ln_two_lower] : 0 < Real.log 2)]
  linarith [ln_two_upper, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) S)]

theorem in_window (hs : 32 ≤ S) (hu : S ≤ n) (hv : v ∈ window n S) :
    -26 < (S:ℝ) * Real.logb 2 ((v:ℝ)/n) ∧ (S:ℝ) * Real.logb 2 ((v:ℝ)/n) ≤ 0 := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hv
  have hp : 0 < v := by omega
  have hn : 0 < n := by omega
  have hs' : (32:ℝ) ≤ S := by exact_mod_cast hs
  have hv' : n < v + width n S := by omega
  have hm := (width_bounds (by omega : 0 < S) hu).2
  have her := Nat.mul_lt_mul_of_pos_right hv' (by omega : 0 < S)
  rw [Nat.add_mul] at her
  have hmn : (n:ℝ)*S < v*S + 9*n := by
    exact_mod_cast (show n*S < v*S + 9*n by omega)
  have hnv : (v:ℝ) ≤ n := by exact_mod_cast hr
  have hcmp : 23*(n:ℝ) < 32*v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnv) (sub_nonneg.mpr hs')]
  have hdiv : (-13:ℝ) < S * (1 - ((v:ℝ)/n)⁻¹) := by
    rw [inv_div]
    field_simp
    linarith
  have hupp := Real.log_le_log (show 0 < (v:ℝ)/n by positivity)
    ((div_le_one (by positivity : (0:ℝ) < n)).mpr hnv)
  rw [Real.log_one] at hupp
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (v:ℝ)/n by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) S)
  have h3 : (0:ℝ) < Real.log 2 := by linarith [ln_two_lower]
  unfold Real.logb
  rw [← mul_div_assoc, lt_div_iff₀ h3, div_le_iff₀ h3]
  constructor
  · linarith [ln_two_lower]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) S) hupp]

def labelSum (L : Labels n S) (x y t : ℕ) := L.A x + L.A y + L.C t

def residue (a b c d : ℕ) : Prop :=
  1 ≤ ((a:ℤ) + b + c - d) % 64 ∧ ((a:ℤ) + b + c - d) % 64 ≤ 6

instance (a b c d : ℕ) : Decidable (residue a b c d) := by unfold residue; infer_instance

theorem residue_reduce (a b c d : ℕ) :
    residue (a%64) (b%64) (c%64) (d%64) ↔ residue a b c d := by
  unfold residue
  omega

namespace Labels
variable (L : Labels n S)
include L

theorem posS : 0 < S := by have := L.small; omega

theorem posN : 0 < n := Nat.sqrt_pos.mp (L.posS.trans_le L.large)

theorem Sn : S ≤ n := L.large.trans (Nat.sqrt_le_self _)

theorem bounds (hx : x ∈ initial n.sqrt) (hy : y ∈ initial n.sqrt) (ht : t ∈ initial n.sqrt) :
    (S:ℝ) * Real.logb 2 (((x*y*t:ℕ):ℝ)/n) ≤ (labelSum L x y t:ℝ) - cutoff n S ∧
    (labelSum L x y t:ℝ) - cutoff n S ≤ (S:ℝ) * Real.logb 2 (((x*y*t:ℕ):ℝ)/n) + 6 := by
  have px := (mem_initial.mp hx).1
  have py := (mem_initial.mp hy).1
  have pt := (mem_initial.mp ht).1
  have pn := L.posN
  simp only [labelSum, Nat.cast_add, Nat.cast_mul]
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)]
  constructor <;> linarith [L.errA _ hx, L.errA _ hy, L.errC _ ht]

theorem sound (hx : x ∈ initial n.sqrt) (hy : y ∈ initial n.sqrt) (ht : t ∈ initial n.sqrt)
    (h : labelSum L x y t ≤ cutoff n S) : x*y*t ≤ n := by
  have hn := L.posN
  have hs := L.posS
  have h' : (labelSum L x y t:ℝ) ≤ cutoff n S := by exact_mod_cast h
  have ha := (L.bounds hx hy ht).1
  by_contra! hgt
  have hh := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num)
    (show (0:ℝ) < 1 by norm_num)
    ((one_lt_div (show (0:ℝ) < n by positivity)).mpr
      (show (n:ℝ) < ((x*y*t:ℕ):ℝ) by exact_mod_cast hgt))
  rw [Real.logb_one] at hh
  linarith [mul_pos (show 0 < (S:ℝ) by positivity) hh]

theorem complete_away (hx : x ∈ initial n.sqrt) (hy : y ∈ initial n.sqrt) (ht : t ∈ initial n.sqrt)
    (h : x*y*t ≤ n - width n S) : labelSum L x y t ≤ cutoff n S := by
  have hp := Nat.mul_pos (Nat.mul_pos (mem_initial.mp hx).1 (mem_initial.mp hy).1) (mem_initial.mp ht).1
  have hu := (L.bounds hx hy ht).2.trans (below_window L.posS L.Sn hp h)
  exact_mod_cast sub_nonpos.mp hu

theorem mask (hx : x ∈ initial n.sqrt) (hy : y ∈ initial n.sqrt) (ht : t ∈ initial n.sqrt)
    (h : x*y*t ∈ window n S) :
    residue (L.A x % 64) (L.A y % 64) (L.C t % 64) (cutoff n S % 64) ↔
      cutoff n S < labelSum L x y t := by
  have h1 := (in_window L.small L.Sn h).1.trans_le (L.bounds hx hy ht).1
  have h2 := (L.bounds hx hy ht).2
  have h3 := (in_window L.small L.Sn h).2
  have h4 : (labelSum L x y t:ℝ) - cutoff n S ≤ 6 := by linarith
  have hl : (-26:ℤ) < (labelSum L x y t:ℤ) - cutoff n S := by exact_mod_cast h1
  have hu : (labelSum L x y t:ℤ) - cutoff n S ≤ 6 := by exact_mod_cast h4
  rw [residue_reduce]
  have hh := BlockSieve.correction_mask _ hl hu
  unfold labelSum at hh ⊢
  unfold residue
  omega

end Labels
end BSV2

