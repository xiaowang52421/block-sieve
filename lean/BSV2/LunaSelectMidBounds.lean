import BSV2.LunaSelectMid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The midpoint approximation to each logarithmic increment. -/
namespace BSV2.Grid
open Finset
variable {N i j : ℕ}

theorem midpoint_log (hi : 0 < i) :
    2/(2*(i:ℝ)+1) ≤ Real.log (((i:ℝ)+1)/i) ∧
    Real.log (((i:ℝ)+1)/i) ≤ 2/(2*(i:ℝ)+1) + 1/(i:ℝ)^3 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  let x : ℝ := 1/(2*(i:ℝ)+1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := by dsimp [x]; apply (div_lt_one (by positivity)).mpr; linarith
  have he : (1+x)/(1-x) = ((i:ℝ)+1)/i := by
    dsimp [x]
    field_simp
    ring
  have hl : x ≤ 1/2 * Real.log ((1+x)/(1-x)) := by
    simpa using Real.sum_range_le_log_div hx hx' 1
  have hu : 1/2 * Real.log ((1+x)/(1-x)) ≤ x + x^3/(1-x^2) := by
    simpa using Real.log_div_le_sum_range_add hx hx' 1
  rw [he] at hl hu
  have hr : 2*x^3/(1-x^2) ≤ 1/(i:ℝ)^3 := by
    have hi'' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hx₂ : x ≤ 1/(2*(i:ℝ)) := by dsimp [x]; gcongr; linarith
    have hx₃ : x ≤ 1/2 := by dsimp [x]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
    have hp : (1/2:ℝ) ≤ 1-x^2 := by nlinarith
    calc
      _ ≤ 2*x^3/(1/2:ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hp
      _ ≤ 2*(1/(2*(i:ℝ)))^3/(1/2:ℝ) := by gcongr
      _ ≤ 1/(i:ℝ)^3 := by field_simp; nlinarith [pow_pos hi' 3]
  dsimp [x] at hl hu hr
  constructor
  · convert (show 2*(1/(2*(i:ℝ)+1)) ≤ Real.log (((i:ℝ)+1)/i) by linarith) using 1
    ring
  · have : 2 * ((1/(2*(i:ℝ)+1)) + (1/(2*(i:ℝ)+1))^3 /
        (1-(1/(2*(i:ℝ)+1))^2)) ≤ 2/(2*(i:ℝ)+1) + 1/(i:ℝ)^3 := by
      rw [mul_add, ← mul_div_assoc, mul_one]
      rw [mul_div_assoc] at hr
      linarith only [hr]
    linarith

theorem midpoint_summand (hN : 0 < N) (hi : N ≤ i) :
    (N:ℝ)^3 * (Real.log (↑(i+1:ℕ)) - Real.log i) - 2 ≤
      ((2*N^3/(2*i+1):ℕ):ℝ) ∧
    ((2*N^3/(2*i+1):ℕ):ℝ) ≤
      (N:ℝ)^3 * (Real.log (↑(i+1:ℕ)) - Real.log i) + 2 := by
  have hi' := hN.trans_le hi
  have hr : (N:ℝ) ≤ i := by exact_mod_cast hi
  have hl := midpoint_log hi'
  rw [Real.log_div (by positivity) (by positivity)] at hl
  have hb := floor_bracket (u:=2*N^3) (d:=2*i+1) (by omega)
  push_cast at hb
  have he : (N:ℝ)^3 * (2/(2*(i:ℝ)+1)) = (2*(N:ℝ)^3)/(2*i+1) := by ring
  have hf : (N:ℝ)^3 * (1/(i:ℝ)^3) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hr _)
  have h₁ := mul_le_mul_of_nonneg_left hl.1 (by positivity : 0 ≤ (N:ℝ)^3)
  have h₂ := mul_le_mul_of_nonneg_left hl.2 (by positivity : 0 ≤ (N:ℝ)^3)
  rw [he] at h₁
  rw [mul_add,he] at h₂
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem midpointSum_bounds (hN : 0 < N) (hl : N ≤ j) (hr : j ≤ 2*N) :
    (N:ℝ)^3 * Real.log ((j:ℝ)/N) - 2*N ≤ (midpointSum N j : ℝ) ∧
    (midpointSum N j : ℝ) ≤ (N:ℝ)^3 * Real.log ((j:ℝ)/N) + 2*N := by
  have hp := hN.trans_le hl
  have slo := sum_le_sum (s:=Ico N j) (fun i hi => (midpoint_summand hN (mem_Ico.mp hi).1).1)
  have shi := sum_le_sum (s:=Ico N j) (fun i hi => (midpoint_summand hN (mem_Ico.mp hi).1).2)
  have logsum : (∑ i ∈ Ico N j, (Real.log (↑(i+1:ℕ)) - Real.log i)) =
      Real.log j - Real.log N := sum_Ico_sub (fun i => Real.log i) hl
  have hc : ((j-N:ℕ):ℝ) ≤ N := by exact_mod_cast (show j-N ≤ N by omega)
  rw [sum_sub_distrib, ← mul_sum, logsum, sum_const, Nat.card_Ico, nsmul_eq_mul] at slo
  rw [sum_add_distrib, ← mul_sum, logsum, sum_const, Nat.card_Ico, nsmul_eq_mul] at shi
  rw [Real.log_div (by positivity) (by positivity)]
  unfold midpointSum
  push_cast
  constructor <;> linarith

theorem midpointSum_abs (hN : 0 < N) (hl : N ≤ j) (hr : j ≤ 2*N) :
    |(midpointSum N j : ℝ) - (N:ℝ)^3 * Real.log ((j:ℝ)/N)| ≤ 2*N := by
  have h := midpointSum_bounds hN hl hr
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

end BSV2.Grid
