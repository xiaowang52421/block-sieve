import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quantitative part of Lemma 2.3. The radix, the auxiliary rank and the
recursion are concrete natural-number functions. `work` counts a base case
of at most C u² operations and a nonrecursive layer of C u bits(u) operations.
The theorem that a given algorithm respects those per-step bounds is separate.
-/
namespace BSV2.ShortCost

def bits (u : ℕ) : ℕ := Nat.log 2 u + 1

def radixExp (lam u : ℕ) : ℕ := Nat.clog (lam^2) (16*u)

def radix (lam u : ℕ) : ℕ := lam ^ radixExp lam u

def degree (lam u : ℕ) : ℕ := (lam-1) * (radix lam u / lam)

def halfWidth (lam u : ℕ) : ℕ := (degree lam u + 1) / 2

variable {lam u : ℕ}

theorem bits_pos (u : ℕ) : 0 < bits u := Nat.succ_pos _

theorem bits_mono {u v : ℕ} (h : u ≤ v) : bits u ≤ bits v :=
  Nat.succ_le_succ (Nat.log_mono_right h)

theorem lt_pow_bits (u : ℕ) : u < 2^bits u := Nat.lt_pow_succ_log_self (by decide) _

theorem lam_bound (hl : lam=2 ∨ lam=3) : 2 ≤ lam ∧ lam ≤ 3 := by omega

theorem lam_sq_bound (hl : lam=2 ∨ lam=3) : 1 < lam^2 ∧ lam^2 ≤ 9 := by
  rcases hl with rfl | rfl <;> decide

theorem radixExp_pos (hl : lam=2 ∨ lam=3) (hu : 0 < u) : 0 < radixExp lam u :=
  Nat.clog_pos (lam_sq_bound hl).1 (by omega)

theorem radix_pos (hl : lam=2 ∨ lam=3) (u : ℕ) : 0 < radix lam u :=
  Nat.pow_pos (by omega)

theorem radix_square (lam u : ℕ) : (radix lam u)^2 = (lam^2)^(radixExp lam u) := by
  rw [radix,← pow_mul, mul_comm _ 2, pow_mul]

theorem radix_minimal (hl : lam=2 ∨ lam=3) (u k : ℕ) :
    radixExp lam u ≤ k ↔ 16*u ≤ (lam^k)^2 := by
  rw [radixExp, Nat.clog_le_iff_le_pow (lam_sq_bound hl).1, ← pow_mul, mul_comm 2, pow_mul]

theorem radix_lower (hl : lam=2 ∨ lam=3) (u : ℕ) :
    16*u ≤ (radix lam u)^2 := by
  rw [radix_square]
  exact Nat.le_pow_clog (lam_sq_bound hl).1 _

theorem radix_upper (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    (radix lam u)^2 < 144*u := by
  have hlow : (lam^2)^((radixExp lam u).pred) < 16*u :=
    Nat.pow_pred_clog_lt_self _ (by omega)
  have hpos := radixExp_pos hl hu
  have hsq := lam_sq_bound hl
  rw [radix_square]
  calc
    _ = (lam^2)^((radixExp lam u).pred) * lam^2 := by
      rw [← pow_succ, show (radixExp lam u).pred + 1 = radixExp lam u from
        Nat.succ_pred_eq_of_pos hpos]
    _ < (16*u)*lam^2 := Nat.mul_lt_mul_of_pos_right hlow (by omega)
    _ ≤ (16*u)*9 := Nat.mul_le_mul_left _ hsq.2
    _ = _ := by ring

theorem radix_div (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    (radix lam u / lam) * lam = radix lam u := by
  exact Nat.div_mul_cancel (by
    unfold radix
    have he := radixExp_pos hl hu
    simpa using (show lam^1 ∣ lam^(radixExp lam u) from Nat.pow_dvd_pow _ he))

theorem degree_step (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    degree lam u + radix lam u / lam = radix lam u := by
  unfold degree
  have h := radix_div hl hu
  rcases hl with rfl | rfl <;> simp only [Nat.reduceSub] <;> omega

theorem degree_le (_hl : lam=2 ∨ lam=3) (u : ℕ) : degree lam u ≤ radix lam u := by
  unfold degree
  calc
    _ ≤ lam * (radix lam u / lam) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ _ := Nat.mul_div_le _ _

theorem degree_twice (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    radix lam u ≤ 2 * degree lam u := by
  have h := degree_step hl hu
  unfold degree at *
  rcases hl with rfl | rfl <;> simp only [Nat.reduceSub] at * <;> omega

theorem degree_pos (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    0 < degree lam u := by
  have := degree_twice hl hu
  have := radix_pos hl u
  omega

theorem radix_degree_le (hl : lam=2 ∨ lam=3) (u : ℕ) :
    radix lam u * degree lam u ≤ 144*u := by
  by_cases hu : u=0
  · subst u
    rcases hl with rfl | rfl <;> decide
  calc
    _ ≤ (radix lam u)^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (degree_le hl u)
    _ ≤ _ := (radix_upper hl (by omega)).le

theorem degree_lt (hl : lam=2 ∨ lam=3) (hu : 144 ≤ u) : degree lam u < u := by
  have hr : (radix lam u)^2 < u^2 := by
    exact (radix_upper hl (by omega : 0 < u)).trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hu)
  exact (degree_le hl u).trans_lt ((Nat.pow_lt_pow_iff_left (by decide)).mp hr)

theorem half_pos (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    0 < halfWidth lam u := by
  unfold halfWidth
  have := degree_pos hl hu
  omega

theorem no_wrap_inner (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    2 * (halfWidth lam u - 1) < degree lam u := by
  unfold halfWidth
  have := degree_pos hl hu
  omega

theorem no_wrap_outer (hl : lam=2 ∨ lam=3) (hu : 0 < u) :
    2 * ((u-1)/halfWidth lam u) < radix lam u := by
  have hc := degree_twice hl hu
  have hw : radix lam u ≤ 4 * halfWidth lam u := by unfold halfWidth; omega
  have hr := radix_lower hl u
  rw [sq] at hr
  have ha := (Nat.mul_le_mul_left (radix lam u) hw)
  have hb : 16*u ≤ 4 * (radix lam u * halfWidth lam u) := by
    rw [mul_left_comm] at ha
    exact hr.trans ha
  have hd := Nat.div_mul_le_self (u-1) (halfWidth lam u)
  apply Nat.lt_of_mul_lt_mul_right (a := halfWidth lam u)
  rw [mul_assoc]
  omega

theorem large_input (hu : 32 < bits u) : 2^32 ≤ u := by
  have hp : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp [bits] at hu
  have ht : 32 ≤ Nat.log 2 u := by unfold bits at hu; omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.pow_log_le_self _ hp)

theorem recursive_smaller (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) : degree lam u < u :=
  degree_lt hl ((by decide : 144 ≤ 2^32).trans (large_input hu))

theorem degree_bits (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    4 * bits (degree lam u) ≤ 3 * bits u := by
  have hu0 : 0 < u := (by decide : 0 < 2^32).trans_le (large_input hu)
  have hp := degree_pos hl hu0
  have htop : 2 ^ (Nat.log 2 (degree lam u) * 2) < 2 ^ (bits u + 8) := by
    calc
      _ = (2^(Nat.log 2 (degree lam u)))^2 := pow_mul _ _ _
      _ ≤ (degree lam u)^2 := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne') _
      _ ≤ (radix lam u)^2 := Nat.pow_le_pow_left (degree_le hl _) _
      _ < 144*u := radix_upper hl hu0
      _ ≤ u*2^8 := by omega
      _ < _ := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt_pow_bits u) (by decide)
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htop
  unfold bits at *
  omega

theorem bits_shrink (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    288 * (bits (degree lam u))^32 ≤ (bits u)^32 := by
  have hstep := Nat.pow_le_pow_left (degree_bits hl hu) 32
  rw [mul_pow,mul_pow] at hstep
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^32 by decide)
  calc
    _ = 288 * (4^32 * (bits (degree lam u))^32) := Nat.mul_left_comm _ _ _
    _ ≤ 288 * (3^32 * (bits u)^32) := Nat.mul_le_mul_left _ hstep
    _ = 288*3^32 * (bits u)^32 := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem call_shrink (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    2*radix lam u*(degree lam u)*(bits (degree lam u))^32 ≤ u*(bits u)^32 := by
  calc
    _ = 2*(radix lam u*degree lam u)*(bits (degree lam u))^32 :=
      congrArg (· * (bits (degree lam u))^32) (Nat.mul_assoc ..)
    _ ≤ 2*(144*u)*(bits (degree lam u))^32 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (radix_degree_le hl _))
    _ = u*(288*(bits (degree lam u))^32) := by
      rw [← Nat.mul_assoc 2, Nat.mul_comm (2*144), Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (bits_shrink hl hu)

/-- A concrete cost recursion. The cutoff is fixed, independently of C and the input. -/
def work (lam C : ℕ) (hl : lam=2 ∨ lam=3) (u : ℕ) : ℕ :=
  if _h : 32 < bits u then
    radix lam u * work lam C hl (degree lam u) + C*u*bits u
  else C*u^2
termination_by u
decreasing_by exact recursive_smaller hl _h

theorem work_small (hl : lam=2 ∨ lam=3) (C : ℕ) (hu : bits u ≤ 32) :
    work lam C hl u = C*u^2 := by rw [work, dite_eq_right (by omega)]

theorem work_large (hl : lam=2 ∨ lam=3) (C : ℕ) (hu : 32 < bits u) :
    work lam C hl u = radix lam u * work lam C hl (degree lam u) + C*u*bits u := by
  rw [work,dite_eq_left hu]

private theorem rearrange (a t K b : ℕ) :
    2*(a*(K*t*b)) = K*(2*a*t*b) := by ring

theorem work_le (hl : lam=2 ∨ lam=3) (C u : ℕ) :
    work lam C hl u ≤ 2^32*C*u*(bits u)^32 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : 32 < bits u
    · rw [work_large hl C hu]
      have hstep : 2*(radix lam u * work lam C hl (degree lam u)) ≤
          2^32*C*u*(bits u)^32 := by
        calc
          _ ≤ 2*(radix lam u*(2^32*C*degree lam u*(bits (degree lam u))^32)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih _ (recursive_smaller hl hu)))
          _ = (2^32*C)*(2*radix lam u*degree lam u*(bits (degree lam u))^32) := rearrange ..
          _ ≤ (2^32*C)*(u*(bits u)^32) := Nat.mul_le_mul_left _ (call_shrink hl hu)
          _ = _ := (Nat.mul_assoc ..).symm
      have hover : 2*(C*u*bits u) ≤ 2^32*C*u*(bits u)^32 := by
        have hp : bits u ≤ (bits u)^32 := by
          simpa only [pow_one] using Nat.pow_le_pow_right (bits_pos u) (by decide : 1 ≤ 32)
        rw [← mul_assoc 2, ← mul_assoc 2]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hp
      omega
    · rw [work_small hl C (by omega)]
      have hu' : u ≤ 2^32 := (lt_pow_bits u).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ = u*(C*u) := by ring
        _ ≤ 2^32*(C*u) := Nat.mul_le_mul_right _ hu'
        _ ≤ _ := by
          rw [← mul_assoc]
          exact Nat.le_mul_of_pos_right _ (pow_pos (bits_pos _) _)

/-- An implementation with these local bounds is dominated by the explicit recurrence. -/
theorem le_work (hl : lam=2 ∨ lam=3) (C : ℕ) (f : ℕ → ℕ)
    (hbase : ∀ x, bits x ≤ 32 → f x ≤ C*x^2)
    (hstep : ∀ x, 32 < bits x → f x ≤ radix lam x * f (degree lam x) + C*x*bits x)
    (u : ℕ) : f u ≤ work lam C hl u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : 32 < bits u
    · rw [work_large hl C hu]
      exact (hstep u hu).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (ih _ (recursive_smaller hl hu))) _)
    · rw [work_small hl C (by omega)]
      exact hbase u (by omega)

theorem radix_lt (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    radix lam u < u := by
  have hp : 144 ≤ u := (by decide : 144 ≤ 2^32).trans (large_input hu)
  have ht : (radix lam u)^2 < u^2 :=
    (radix_upper hl (by omega : 0 < u)).trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hp)
  exact (Nat.pow_lt_pow_iff_left (by decide)).mp ht

theorem radixExp_le_bits (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    radixExp lam u ≤ bits u := by
  have hr : 2^(radixExp lam u) ≤ radix lam u :=
    Nat.pow_le_pow_left (lam_bound hl).1 _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hr.trans ((radix_lt hl hu).le.trans (lt_pow_bits u).le))

/-- Explicit allowance for a constant number of passes per radix stage. -/
theorem layer_le (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) :
    radix lam u * degree lam u * (radixExp lam u + 1) ≤ 288 * u * bits u := by
  have hs := radixExp_le_bits hl hu
  exact (Nat.mul_le_mul (radix_degree_le hl _) (by omega : radixExp lam u + 1 ≤
    2*bits u)).trans_eq (by ring)

theorem work_poly_le (hl : lam=2 ∨ lam=3) (C u : ℕ) :
    work lam C hl u ≤ 2^32*C*(u+1)^33 := by
  have hb : bits u ≤ u+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  refine (work_le hl C u).trans ?_
  rw [mul_assoc _ u, pow_succ _ 32, mul_comm ((u+1)^32) (u+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left hb 32))

private theorem shrink_gen_arith (a c u : ℕ) (ha : 0 < a) (hc : c ≤ a)
    (hu : a < u) (hh : 663552 ≤ u) (h : a^2 ≤ 144*u) :
    2*a*(c+1)^4 ≤ (u+1)^4 := by
  calc
    _ ≤ 2*a*(2*a)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    _ = 32*a*(a^2)^2 := by ring
    _ ≤ 32*u*(144*u)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu.le) (Nat.pow_le_pow_left h 2)
    _ = 663552*u^3 := by ring
    _ ≤ u*u^3 := Nat.mul_le_mul_right _ hh
    _ = u^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _

theorem generator_shrink (hl : lam=2 ∨ lam=3) (hu : 32 < bits u) (D : ℕ) :
    2*radix lam u*(degree lam u + 1)^(D+4) ≤ (u+1)^(D+4) := by
  have hv : 663552 ≤ u := (by decide : 663552 ≤ 2^32).trans (large_input hu)
  have hg := shrink_gen_arith _ _ _ (radix_pos hl u) (degree_le hl _) (radix_lt hl hu)
    hv (radix_upper hl (by omega : 0 < u)).le
  rw [add_comm D, pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul hg (Nat.pow_le_pow_left (Nat.succ_le_succ (recursive_smaller hl hu).le) D)

/-- If each individual construction step costs C·(u+1)^D, the whole recursive
generation uses an exponent increased by only four. This is a rule for composing
an independently justified local generation bound. -/
theorem generator_le (hl : lam=2 ∨ lam=3) (C D : ℕ) (f : ℕ → ℕ)
    (hbase : ∀ x, bits x ≤ 32 → f x ≤ C*(x+1)^D)
    (hstep : ∀ x, 32 < bits x →
      f x ≤ radix lam x * f (degree lam x) + C*(x+1)^D)
    (u : ℕ) : f u ≤ 2*C*(u+1)^(D+4) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hsmall : C*(u+1)^D ≤ C*(u+1)^(D+4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [mul_assoc 2, two_mul]
    by_cases hu : 32 < bits u
    · refine (hstep u hu).trans (Nat.add_le_add ?_ hsmall)
      calc
        _ ≤ radix lam u * (2*C*(degree lam u+1)^(D+4)) :=
          Nat.mul_le_mul_left _ (ih _ (recursive_smaller hl hu))
        _ = C * (2*radix lam u * (degree lam u+1)^(D+4)) := by
          exact (show ∀ a b : ℕ, a*(2*C*b) = C*(2*a*b) by intro a b; ring) _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (generator_shrink hl hu D)
    · exact ((hbase u (by omega)).trans hsmall).trans (Nat.le_add_right _ _)

end BSV2.ShortCost
