import BSV2.RAMNat

/-! The integer length parameters of the article. All peak bounds are
polynomial in the input word n. A single logarithmic word size suffices. -/
namespace BSV2.RAM
open Expr Cost
variable {n B c : ℕ}

def wordBits (n c : ℕ) := (Nat.log 2 (n+2)+1) * c

theorem word_fits (n : ℕ) (hc : 0 < c) :
    (n+2)^c < 2^wordBits n c := by
  rw [wordBits,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2)) hc.ne'

theorem word_bits_bounds (n : ℕ) (hc : 0 < c) :
    Nat.log 2 (n+2) ≤ wordBits n c ∧ wordBits n c ≤ 2*c*Nat.log 2 (n+2) := by
  have h : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by simp)
  constructor
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)
  · rw [wordBits,mul_right_comm]
    exact Nat.mul_le_mul_right c (by omega)

theorem height_clog (hn : 0 < n) : Nat.clog 2 (n.sqrt+1) = H n := by
  have h := Nat.sqrt_pos.mpr hn
  have hu : n.sqrt < 2^H n := Nat.lt_pow_succ_log_self (by decide) _
  have hl := Nat.pow_log_le_self 2 h.ne'
  exact le_antisymm (Nat.clog_le_of_le_pow hu)
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_succ_of_le hl))

theorem height_le (hn : 0 < n) : H n ≤ n.sqrt :=
  Nat.log_lt_self _ (Nat.sqrt_pos.mpr hn).ne'

theorem ell_le_height (n : ℕ) : ell n ≤ H n + 1 := Nat.succ_le_succ (clog_le _)

theorem scale_small (hB : (n+2)^3 ≤ B) :
    (n+1)^2 ≤ B ∧ 2*(n+2) ≤ B ∧ n+2 ≤ B := by
  have h : (n+2)^2 ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 3)).trans hB
  exact ⟨(Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) 2).trans h,
    by nlinarith,by nlinarith⟩

def computeHeight : Expr := save (op .add (reg 0) (lit 1)) computeCeil
def computeEll : Expr := op .add computeCeil (lit 1)
def computeCube : Expr := op .mul (op .mul (reg 0) (reg 0)) (reg 0)

theorem height_ok (m s : Mem) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s n.sqrt) B (8*H n+13) (H n) computeHeight := by
  obtain ⟨_,h₁,h₂⟩ := scale_small hB
  have hm := Nat.sqrt_le_self n
  have a : Runs m (push s n.sqrt) B 1 n.sqrt (reg 0) :=
    reg_ok _ _ (s:=push s n.sqrt) (show n.sqrt ≤ B by omega)
  have b := op_ok .add a (lit_ok _ _ (show 1 ≤ B by omega)) (show n.sqrt+1 ≤ B by omega)
  have h := ceil_ok m (push s n.sqrt) (n:=n.sqrt+1) (B:=B) (by omega)
  rw [height_clog hn] at h
  exact (save_ok b h).mono (by simp only [Op.time]; omega)

theorem ell_ok (m s : Mem) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s (H n)) B (8*ell n+3) (ell n) computeEll := by
  obtain ⟨_,h₁,h₂⟩ := scale_small hB
  have hm := (height_le hn).trans (Nat.sqrt_le_self n)
  have a := ceil_ok m s (n:=H n) (B:=B) (by omega)
  have hb : ell n ≤ B := (ell_le_height n).trans (by omega)
  refine (op_ok .add a (lit_ok _ _ (show 1 ≤ B by omega)) hb).mono ?_
  simp only [Op.time,ell]
  omega

theorem cube_ok (m s : Mem) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s (ell n)) B 5 (ell n^3) computeCube := by
  have h := (ell_le_height n).trans (Nat.succ_le_succ ((height_le hn).trans (Nat.sqrt_le_self n)))
  have h3 := (Nat.pow_le_pow_left (show ell n ≤ n+2 by omega) 3).trans hB
  have h2 : ell n ^ 2 ≤ B := (Nat.pow_le_pow_right (ell_pos n) (by decide : 2 ≤ 3)).trans h3
  have a : Runs m (push s (ell n)) B 1 (ell n) (reg 0) :=
    reg_ok _ _ (s:=push s (ell n)) ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans h2)
  rw [pow_succ,sq] at h3 ⊢
  rw [sq] at h2
  exact op_ok .mul (op_ok .mul a a h2) a h3

end BSV2.RAM
