import BSV2.Balance
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace BSV2.Cost

open Real

theorem shift_eq_floor_logb (n d : ℕ) :
    shift n 1 d = ⌊Real.logb 2 (H n : ℝ) / (d : ℝ)⌋₊ := by
  rw [Nat.floor_div_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
    Real.natFloor_logb_natCast]
  simp [shift]

theorem sharp_group_bounds (n d : ℕ) (hd : 0 < d) :
    (groupSize n 1 d : ℝ) ≤ (H n : ℝ) ^ (1 / (d : ℝ)) ∧
    (H n : ℝ) ^ (1 / (d : ℝ)) < 2 * (groupSize n 1 d : ℝ) := by
  let k := Nat.log 2 (H n)
  let q := k / d
  have hs : shift n 1 d = q := by simp [shift, q, k]
  have hlo : q * d ≤ k := Nat.div_mul_le_self k d
  have hhi : k + 1 ≤ (q + 1) * d := by
    have h := Nat.lt_mul_div_succ k hd
    change k + 1 ≤ (k / d + 1) * d
    rw [Nat.mul_comm (k / d + 1) d]
    exact h
  have hl : (groupSize n 1 d) ^ d ≤ H n := by
    rw [groupSize, hs, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlo).trans
      (Nat.pow_log_le_self 2 (H_pos n).ne')
  have hh : H n < (2 * groupSize n 1 d) ^ d := by
    calc
      H n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H n)
      _ ≤ (2 * groupSize n 1 d) ^ d := by
        rw [groupSize, hs, ← pow_succ', ← pow_mul]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hhi
  have hl' : (groupSize n 1 d : ℝ) ^ d ≤ (H n : ℝ) := by exact_mod_cast hl
  have hh' : (H n : ℝ) < (2 * (groupSize n 1 d : ℝ)) ^ d := by exact_mod_cast hh
  have hp : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have he (x : ℝ) (hx : 0 ≤ x) : (x ^ d) ^ (1 / (d : ℝ)) = x := by
    rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp, Real.rpow_one]
  constructor
  · calc
      (groupSize n 1 d : ℝ) = ((groupSize n 1 d : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
        (he _ (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hl' hp.le
  · calc
      _ < ((2 * (groupSize n 1 d : ℝ)) ^ d) ^ (1 / (d : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) hh' hp
      _ = _ := he _ (by positivity)

theorem balanced_eq_ceil_div (n d : ℕ) :
    balanced n 1 d = ⌈(n.sqrt : ℝ) / (groupSize n 1 d : ℝ)⌉₊ := by
  have hp := group_pos n 1 d
  have hp' : (0 : ℝ) < groupSize n 1 d := by exact_mod_cast hp
  apply le_antisymm
  · have h : n.sqrt ≤
        ⌈(n.sqrt : ℝ) / (groupSize n 1 d : ℝ)⌉₊ * groupSize n 1 d := by
      exact_mod_cast (div_le_iff₀ hp').1
        (Nat.le_ceil ((n.sqrt : ℝ) / (groupSize n 1 d : ℝ)))
    change (n.sqrt + groupSize n 1 d - 1) / groupSize n 1 d ≤ _
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.succ_mul]
    omega
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp').2
    have h : n.sqrt ≤ balanced n 1 d * groupSize n 1 d :=
      (ceil_size n 1 d).1.trans_eq (Nat.mul_comm _ _)
    exact_mod_cast h

end BSV2.Cost


