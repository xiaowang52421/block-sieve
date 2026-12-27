import BSV2.RAMTagRows

/-! Computing an isolated floor-logarithm on a register by testing
successive powers of two. The test also works at exact powers. -/
namespace BSV2.RAM
open Expr
variable {n x B i : ℕ} {s : Mem}

theorem log_eq_clog (hx : 0 < x) : Nat.clog 2 (x+1) = Nat.log 2 x + 1 :=
  le_antisymm (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _))
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hx.ne')))

theorem log_n_le (hnp : 0 < n) : Nat.log 2 n + 1 ≤ 2*H n := by
  have h : n.sqrt < 2^H n := Nat.lt_pow_succ_log_self (by decide) _
  have hn : n < 2^(2*H n) := by
    rw [two_mul,pow_add]
    exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul h h)
  exact Nat.log_lt_of_lt_pow hnp.ne' hn

def floorE (i : ℕ) := save (nextE i) (op .sub computeCeil (lit 1))

theorem floor_ok (m : Mem) (hi : s i = x) (hx : 0 < x) (hb : 2*(x+2) ≤ B) :
    Runs m s B (8*Nat.log 2 x+24) (Nat.log 2 x) (floorE i) := by
  have a := add_ok (slot_ok m i hi (by omega : x ≤ B)) (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have b := ceil_ok m s (n:=x+1) (B:=B) (by omega)
  rw [log_eq_clog hx] at b
  have c := sub_ok b (lit_ok _ _ (show 1 ≤ B by omega))
  rw [Nat.add_sub_cancel] at c
  exact (save_ok a c).mono (by omega)

end BSV2.RAM
