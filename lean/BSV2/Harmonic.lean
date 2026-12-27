import BSV2.Labels

/-!
Integer label construction. A single table of partial sums of integer quotients
replaces the series in the paper. Its length is O(S), charged to the O(m) scan.
No real number is read by the definitions of the table or labels.
-/
namespace BSV2.Grid
open Finset
variable {x i j N S n : ℕ}

def cumulative (N j : ℕ) := ∑ i ∈ Ico N j, N^2/i

theorem step (h : N ≤ j) :
    cumulative N (j+1) = cumulative N j + N^2/j := by
  unfold cumulative
  exact sum_Ico_succ_top h _

theorem begin_table (N : ℕ) : cumulative N N = 0 := by simp [cumulative]

theorem floor_bracket {u d : ℕ} (hd : 0 < d) :
    ((u/d:ℕ):ℝ) ≤ (u:ℝ)/d ∧ (u:ℝ)/d < ((u/d:ℕ):ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by positivity : (0:ℝ) < d)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ u hd

theorem log_step (hi : 0 < i) :
    1 / ((i:ℝ)+1) ≤ Real.log ((i:ℝ)+1) - Real.log i ∧
    Real.log ((i:ℝ)+1) - Real.log i ≤ 1 / i := by
  rw [← Real.log_div (by positivity) (by positivity)]
  have h₀ : 0 < ((i:ℝ)+1)/i := by positivity
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos h₀)
    rw [inv_div]
    field_simp
    linarith
  · apply (Real.log_le_sub_one_of_pos h₀).trans
    field_simp
    linarith

theorem per_summand (hN : 0 < N) (hi : N ≤ i) :
    (N:ℝ)^2 * (Real.log (↑(i+1:ℕ)) - Real.log i) - 1 ≤ ((N^2/i:ℕ):ℝ) ∧
    ((N^2/i:ℕ):ℝ) ≤ (N:ℝ)^2 * (Real.log (↑(i+1:ℕ)) - Real.log i) + 1 := by
  have hip := hN.trans_le hi
  have hr : (N:ℝ) ≤ i := by exact_mod_cast hi
  have h := floor_bracket (u:=N^2) hip
  rw [Nat.cast_pow] at h
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · have he := mul_le_mul_of_nonneg_left (log_step hip).2 (sq_nonneg (N:ℝ))
    rw [← mul_div_assoc, mul_one] at he
    linarith [h.2]
  · have he := mul_le_mul_of_nonneg_left (log_step hip).1 (sq_nonneg (N:ℝ))
    have hq : (N:ℝ)^2/i ≤ (N:ℝ)^2 * (1/((i:ℝ)+1)) + 1 := by
      field_simp
      nlinarith [sq_nonneg ((i:ℝ)-N)]
    linarith [h.1]

theorem cumulative_error (hN : 0 < N) (hl : N ≤ j) (hr : j ≤ 2*N) :
    (N:ℝ)^2 * Real.log ((j:ℝ)/N) - N ≤ cumulative N j ∧
    (cumulative N j:ℝ) ≤ (N:ℝ)^2 * Real.log ((j:ℝ)/N) + N := by
  have hp := hN.trans_le hl
  have sumlo := sum_le_sum (s:=Ico N j) (fun i hi => (per_summand hN (mem_Ico.mp hi).1).1)
  have sumhi := sum_le_sum (s:=Ico N j) (fun i hi => (per_summand hN (mem_Ico.mp hi).1).2)
  have logsum : (∑ i ∈ Ico N j, (Real.log (↑(i+1:ℕ)) - Real.log i)) =
      Real.log j - Real.log N :=
    sum_Ico_sub (fun i => Real.log i) hl
  have hcard : ((j-N:ℕ):ℝ) ≤ N := by exact_mod_cast (show j-N ≤ N by omega)
  rw [sum_sub_distrib, ← mul_sum, logsum, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at sumlo
  rw [sum_add_distrib, ← mul_sum, logsum, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at sumhi
  unfold cumulative
  rw [Nat.cast_sum, Real.log_div (by positivity) (by positivity)]
  constructor <;> linarith

def slot (N x : ℕ) := (N*x) / 2^(Nat.log 2 x)

theorem slot_range (hN : 0 < N) (hx : 0 < x) : N ≤ slot N x ∧ slot N x < 2*N := by
  have hp := pow_pos (by decide : 0 < 2) (Nat.log 2 x)
  unfold slot
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx.ne'))
  · apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x) hN
    rw [pow_succ] at h
    convert h using 1
    ring

noncomputable def frac (x : ℕ) := Real.logb 2 x - Nat.log 2 x

theorem frac_bounds (hx : 0 < x) : 0 ≤ frac x ∧ frac x ≤ 1 := by
  have hl : (2:ℝ) ^ Nat.log 2 x ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hr : (x:ℝ) < (2:ℝ) ^ (Nat.log 2 x + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have a := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num) (by positivity) hl
  have b := Real.logb_lt_logb (show (1:ℝ) < 2 by norm_num) (by positivity) hr
  rw [log2pow] at a b
  rw [Nat.cast_add, Nat.cast_one] at b
  unfold frac
  constructor <;> linarith

theorem scaled_frac (hx : 0 < x) :
    frac x * Real.log 2 = Real.log ((x:ℝ) / 2^(Nat.log 2 x)) := by
  unfold frac Real.logb
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, sub_mul,
    div_mul_cancel₀ _ (by linarith [ln_two_lower] : Real.log 2 ≠ 0)]

theorem slot_error (hN : 0 < N) (hx : 0 < x) :
    Real.log ((slot N x:ℝ)/N) ≤ frac x * Real.log 2 ∧
    frac x * Real.log 2 ≤ Real.log ((slot N x:ℝ)/N) + 1/N := by
  have h := floor_bracket (u:=N*x) (pow_pos (by decide : 0 < 2) (Nat.log 2 x))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  change (slot N x:ℝ) ≤ _ ∧ _ < (slot N x:ℝ) + 1 at h
  have hj := hN.trans_le (slot_range hN hx).1
  have hl : (slot N x:ℝ)/N ≤ (x:ℝ) / 2^(Nat.log 2 x) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N), mul_comm, ← mul_div_assoc]
    exact h.1
  have hr : (x:ℝ) / 2^(Nat.log 2 x) ≤ ((slot N x:ℝ)+1)/N := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < N), mul_comm, ← mul_div_assoc]
    exact h.2.le
  rw [scaled_frac hx]
  refine ⟨Real.log_le_log (by positivity) hl,(Real.log_le_log (by positivity) hr).trans ?_⟩
  have hq : 1/(slot N x:ℝ) ≤ 1/N :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (slot_range hN hx).1)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  linarith [(log_step hj).2]

end BSV2.Grid

