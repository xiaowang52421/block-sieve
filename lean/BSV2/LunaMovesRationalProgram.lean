import BSV2.LunaMovesRationalSelect
import BSV2.LunaSpaceRationalBudget
import BSV2.LunaMovesFiniteLayout

/-! A single word-RAM program first selects the balanced resolution, then
calls the supplied two-argument program. -/
namespace BSV2.RAM.Rational
open Expr Cost BSV2.RAM.AtResolution

def program (a d : ℕ) (q : Cmd) : Cmd :=
  Cmd.save (selectE a d) (Cmd.call [reg 1, reg 0] q)

def time (a d : ℕ) (T : ℕ → ℕ → ℕ) (n : ℕ) :=
  210*(n.sqrt+1)+T n (balanced n a d)

theorem program_ok {a d b c : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}
    (hd : 0<d) (ha : 4*a≤d) (h : PaperSolves b c T q) :
    CorrectWithin b (c+d+4) (time a d T) (program a d q) := by
  have ha' : a≤d := by omega
  refine ⟨by omega,fun n f g m s hi => ?_⟩
  let K := c+d+4
  let B := 2^wordBits n K-1
  let S := balanced n a d
  have big : (n+2)^(d+3) ≤ B := by
    have hp := (Nat.pow_le_pow_right (by omega : 0<n+2)
      (show d+3 ≤ K by dsimp [K]; omega)).trans_lt
      (word_fits n (show 0<K by dsimp [K]; omega))
    dsimp [B]
    omega
  have h3 : (n+2)^3 ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0<n+2) (by omega : 3≤d+3)).trans big
  have hH : H n ≤ n+1 := by
    have hh := (Nat.log_le_self 2 n.sqrt).trans (Nat.sqrt_le_self n)
    unfold H
    omega
  have hbig2 : 2*(n+3) ≤ B :=
    (show 2*(n+3) ≤ (n+2)^3 by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]).trans h3
  have hn : n≤B := by omega
  have hd' : d ≤ (n+2)^d := (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2≤n+2) d)).le
  have hdB : d ≤ B := hd'.trans
    ((Nat.pow_le_pow_right (by omega : 0<n+2) (by omega : d≤d+3)).trans big)
  have haB : a ≤ B := ha'.trans hdB
  have hp : H n*a ≤ B := by
    calc
      _ ≤ (n+2)*(n+2)^d := Nat.mul_le_mul (by omega) (ha'.trans hd')
      _ = (n+2)^(d+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (n+2)^(d+3) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ B := big
  have ht : Expr.Runs m (push s n) B (200*(n.sqrt+1)) S (selectE a d) :=
    select_ok m (s:=push s n) rfl hd ha' h3 (by omega) haB hdB hp (by omega)
  have hS : S ≤ B := (balanced_le_sqrt n a d).trans ((Nat.sqrt_le_self n).trans hn)
  obtain ⟨w, hw, hout⟩ := h.2 n S (paperRange_balanced hd ha n) f g m
    (push (push s n) S) hi
  have hb : 2^wordBits n c-1 ≤ B :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2)
      (wordBits_mono n (show c≤K by dsimp [K]; omega))) _
  have hw' : Cmd.Runs m (frame (push (push s n) S) [n,S]) B (T n S) w q :=
    ⟨hw.1,hw.2.1,hw.2.2.1.trans hb,hw.2.2.2⟩
  have args : Args m (push (push s n) S) B 4 [n,S] [reg 1,reg 0] :=
    .cons (reg_ok m 1 hn) (.cons (reg_ok m 0 hS) .nil)
  refine ⟨w, ?_, hout⟩
  have Hrun := Cmd.save_ok ht (Cmd.call_ok args hw')
  change Cmd.Runs m (push s n) B (time a d T n) w (program a d q)
  exact Hrun.mono (by dsimp [time, S]; omega)

theorem tables_ok {a d b c : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}
    (hd : 0<d) (ha : 4*a≤d) (h : PaperSolves b c T q) :
    TablesWithin b (c+d+4) (time a d T) (program a d q) :=
  correctWithin_iff_tablesWithin.mp (program_ok hd ha h)

end BSV2.RAM.Rational
