import BSV2.RAMRules
import Mathlib.Data.Nat.Prime.Defs

/-! Trial division as finite code. No primality oracle occurs in the
interpreter. The loop checks 2 through q-1, including the empty loop
for q = 2. -/
namespace BSV2.RAM
open Expr Trace
variable {m s : Mem} {q i B t : ℕ}

def flag (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

@[simp] theorem flag_zero {p : Prop} [Decidable p] : flag p = 0 ↔ ¬p := by
  unfold flag
  split <;> simp_all

@[simp] theorem flag_one {p : Prop} [Decidable p] : flag p = 1 ↔ p := by
  unfold flag
  split <;> simp_all

theorem flag_le (p : Prop) [Decidable p] : flag p ≤ 1 := by unfold flag; split <;> decide

theorem op_add {a b : Expr} {x y u : ℕ} (h1 : Runs m s B t x a) (h2 : Runs m s B u y b)
    (h : x+y ≤ B) : Runs m s B (t+(u+1)) (x+y) (op .add a b) := op_ok .add h1 h2 h

theorem op_mul {a b : Expr} {x y u : ℕ} (h1 : Runs m s B t x a) (h2 : Runs m s B u y b)
    (h : x*y ≤ B) : Runs m s B (t+(u+1)) (x*y) (op .mul a b) := op_ok .mul h1 h2 h

theorem op_sub {a b : Expr} {x y u : ℕ} (h1 : Runs m s B t x a) (h2 : Runs m s B u y b) :
    Runs m s B (t+(u+2)) (x-y) (op .sub a b) :=
  op_ok .sub h1 h2 ((Nat.sub_le ..).trans (result_le h1))

theorem op_mod {a b : Expr} {x y u : ℕ} (h1 : Runs m s B t x a) (h2 : Runs m s B u y b)
    (hy : 0 < y) : Runs m s B (t+(u+1)) (x%y) (op .mod a b) :=
  op_ok .mod h1 h2 ((Nat.mod_lt x hy).le.trans (result_le h2)) (by
    simpa [Op.legal] using hy.ne')

theorem op_min {a b : Expr} {x y u : ℕ} (h1 : Runs m s B t x a) (h2 : Runs m s B u y b) :
    Runs m s B (t+(u+2)) (min x y) (op .min a b) :=
  op_ok .min h1 h2 ((min_le_left _ _).trans (result_le h1))

/-- Index 0 is the accumulated bit, 1 the counter and 2 the candidate. -/
def trialStep := branch (op .mod (reg 2) (op .add (reg 1) (lit 2))) (reg 0) (lit 0)

def trial (e : Expr) :=
  save e (branch (op .lt (lit 1) (reg 0))
    (fold (op .sub (reg 0) (lit 2)) (lit 1) trialStep) (lit 0))

def passed (q i : ℕ) : ℕ :=
  flag (∀ j < i, ¬(j+2) ∣ q)

theorem passed_zero (q : ℕ) : passed q 0 = 1 := by simp [passed]

theorem passed_step (q i : ℕ) :
    passed q (i+1) = if q%(i+2) = 0 then 0 else passed q i := by
  simp only [passed,flag,← Nat.dvd_iff_mod_eq_zero,Nat.forall_lt_succ_right]
  split_ifs <;> simp_all

theorem passed_prime (hq : 2 ≤ q) : passed q (q-2) = flag q.Prime := by
  have h : (∀ j < q-2, ¬ (j+2) ∣ q) ↔ q.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨fun u => ⟨hq,fun d hd hlt => ?_⟩, fun u j hj =>
      u.2 (j+2) (by omega) (by omega)⟩
    simpa only [Nat.sub_add_cancel hd] using u (d-2) (by omega)
  simp only [passed,flag,h]

theorem trial_step (m s : Mem) (hq : q ≤ B) (hi : i < q-2) :
    Runs m (push (push (push s q) i) (passed q i)) B 7 (passed q (i+1)) trialStep := by
  let u := push (push (push s q) i) (passed q i)
  have hx : Runs m u B 1 q (reg 2) := reg_ok _ _ (s:=u) hq
  have hy : Runs m u B 1 i (reg 1) := reg_ok _ _ (s:=u) (by change i ≤ B; omega)
  have h := op_mod hx (op_add hy (lit_ok m u (by omega : 2 ≤ B)) (by omega)) (by omega)
  rw [passed_step]
  split
  next h0 =>
    rw [h0] at h
    exact no_ok h _ (lit_ok _ _ (Nat.zero_le _))
  next h0 =>
    exact yes_ok h h0 (reg_ok _ 0 (s:=u) ((flag_le _).trans (by omega))) _

theorem trial_ok {e : Expr} {Q : ℕ} (he : Runs m s B t q e)
    (hq : q ≤ Q) (hB : 2 ≤ B) :
    Runs m s B (t+12+Q*10) (flag q.Prime) (trial e) := by
  have hqB := result_le he
  have hx : Runs m (push s q) B 1 q (reg 0) := reg_ok _ _ (s:=push s q) hqB
  have hy := lt_ok (lit_ok m (push s q) (by omega : 1 ≤ B)) hx (by omega)
  by_cases hp : 1 < q
  · rw [ite_eq_left hp] at hy
    have hl := fold_ok (op_sub hx (lit_ok m (push s q) hB))
      (lit_ok m (push s q) (by omega : 1 ≤ B)) (by omega) (passed q) (passed_zero _)
      (fun i hi => trial_step m s hqB hi)
    rw [passed_prime hp] at hl
    exact (save_ok he (yes_ok hy (by decide) hl (lit 0))).mono (by omega)
  · rw [ite_eq_right hp] at hy
    rw [flag_zero.mpr (fun h => hp h.one_lt)]
    exact (save_ok he (no_ok hy _ (lit_ok _ _ (Nat.zero_le _)))).mono (by omega)

end BSV2.RAM
