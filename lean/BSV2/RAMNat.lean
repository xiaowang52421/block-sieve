import BSV2.RAMSelect

/-! Parameter computation from a single input word. Square root stops as
soon as the next square exceeds the input. Ceiling logarithm compares the
input to consecutive powers of two. Neither loop runs to n by default. -/
namespace BSV2.RAM
open Expr Trace Cost
variable {n i B : ℕ}

def squareTest : Expr :=
  save (op .add (reg 0) (lit 1))
    (op .lt (op .mul (reg 0) (reg 0)) (op .add (reg 2) (lit 1)))

def computeRoot : Expr := seek (reg 0) squareTest

theorem square_test_ok (m s : Mem) (hi : i ≤ n.sqrt) (hB : (n+1)^2 ≤ B) :
    Runs m (push (push s n) i) B 11 (if i < n.sqrt then 1 else 0) squareTest := by
  have h1 : n+1 ≤ B := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hB
  have h2 := hi.trans (Nat.sqrt_le_self _)
  have h3 : (i+1)*(i+1) ≤ B := by
    rw [sq] at hB
    exact (Nat.mul_le_mul (Nat.succ_le_succ h2) (Nat.succ_le_succ h2)).trans hB
  let v := push (push s n) i
  let u := push v (i+1)
  have a : Runs m v B 1 i (reg 0) := reg_ok _ _ (s:=v) (show i ≤ B by omega)
  have b : Runs m u B 1 (i+1) (reg 0) := reg_ok _ _ (s:=u) (show i+1 ≤ B by omega)
  have c : Runs m u B 1 n (reg 2) := reg_ok _ _ (s:=u) (show n ≤ B by omega)
  have d := op_ok .add a (lit_ok _ _ (show 1 ≤ B by omega)) (show i+1 ≤ B by omega)
  have e := op_ok .mul b b h3
  have f := op_ok .add c (lit_ok _ _ (show 1 ≤ B by omega)) h1
  have h := save_ok d (lt_ok e f (by omega))
  change Runs m v B 11 (if (i+1)*(i+1) < n+1 then 1 else 0) squareTest at h
  simp only [Nat.lt_succ_iff,← Nat.le_sqrt,Nat.succ_le_iff] at h
  exact h

theorem root_ok (m s : Mem) (hB : (n+1)^2 ≤ B) :
    Runs m (push s n) B (14*n.sqrt+15) n.sqrt computeRoot := by
  have hn : n ≤ B := (Nat.le_succ n).trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hB)
  have a : Runs m (push s n) B 1 n (reg 0) := reg_ok _ _ (s:=push s n) hn
  exact (seek_ok a (Nat.sqrt_le_self n) ((Nat.sqrt_le_self n).trans hn)
    (fun _ hi => square_test_ok m s hi hB)).mono (by omega)

def powTest : Expr := op .lt (op .shl (lit 1) (reg 0)) (reg 1)

def computeCeil : Expr := seek (reg 0) powTest

theorem clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem exp_clog (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2*(n+1) := by
  by_cases h : 1 < n
  · have h' := Nat.pow_pred_clog_lt_self 2 h
    have hm := Nat.clog_pos (by decide : 1 < 2) h
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hm,pow_succ]
    omega
  · rw [Nat.clog_of_right_le_one (le_of_not_gt h),pow_zero]
    omega

theorem ceil_test_ok (m s : Mem) (hi : i ≤ Nat.clog 2 n) (hB : 2*(n+1) ≤ B) :
    Runs m (push (push s n) i) B 5 (if i < Nat.clog 2 n then 1 else 0) powTest := by
  let v := push (push s n) i
  have hx := hi.trans (clog_le n)
  have a : Runs m v B 1 i (reg 0) := reg_ok _ _ (s:=v) (show i ≤ B by omega)
  have b : Runs m v B 1 n (reg 1) := reg_ok _ _ (s:=v) (show n ≤ B by omega)
  have hp : 1 <<< i ≤ B := by
    rw [Nat.one_shiftLeft]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ((exp_clog n).trans hB)
  have e := op_ok .shl (lit_ok _ _ (show 1 ≤ B by omega)) a hp
  have h := lt_ok e b (by omega)
  change Runs m v B 5 (if 1 <<< i < n then 1 else 0) powTest at h
  simp only [Nat.one_shiftLeft,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)] at h
  exact h

theorem ceil_ok (m s : Mem) (hB : 2*(n+1) ≤ B) :
    Runs m (push s n) B (8*Nat.clog 2 n+9) (Nat.clog 2 n) computeCeil := by
  have a : Runs m (push s n) B 1 n (reg 0) :=
    reg_ok _ _ (s:=push s n) (show n ≤ B by omega)
  have hl := clog_le n
  exact (seek_ok a hl (by omega) (fun _ hi => ceil_test_ok m s hi hB)).mono (by omega)

end BSV2.RAM
