import BSV2.LunaMovesHighDigit

/-! Fixed-size expressions for a leading digit and its table lookup. -/
namespace BSV2.RAM.Lookup
open Expr
variable {m s : Mem} {B d i j l r N J x a : ℕ}

def highPowE (l : ℕ) : ℕ → Expr
  | 0 => lit 1
  | a+1 => op .mul (highPowE l a) (reg l)

theorem highPow_ok (m s : Mem) (hn : 0 < N) (hl : s l = N) (hb : N^a ≤ B) :
    Runs m s B (1+2*a) (N^a) (highPowE l a) := by
  induction a with
  | zero =>
    simpa only [highPowE, pow_zero, Nat.mul_zero, Nat.add_zero] using lit_ok m s hb
  | succ a ih =>
    have hp : N^a*N ≤ B := by simpa only [pow_succ] using hb
    have hnB : N ≤ B := (show N ≤ N^a*N from
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right N (pow_pos hn a))).trans hp
    have hpa : N^a ≤ B := (Nat.le_mul_of_pos_right _ hn).trans hp
    have h := mul_ok (ih hpa) (slot_ok m l hl hnB) hp
    simpa only [highPowE, pow_succ, Nat.mul_succ, Nat.add_assoc] using
      h.mono (show 1+2*a+(1+1) ≤ 1+2*(a+1) by omega)

def highPartE (i j l r a : ℕ) :=
  op .add (op .mul (lit a) (reg j))
    (indexE i (op .div (reg r) (highPowE l a)))

theorem highPart_ok (m s : Mem) (hN : N = 2^J) (hJ0 : 0 < J) (hn : 0 < N) (ha0 : 0 < a)
    (ha : a ≤ 3) (hb : N^4 ≤ B) (hd : d+(N+1) ≤ B)
    (hi : s i = d) (hj : s j = J) (hl : s l = N) (hr : s r = x)
    (hx : N^a ≤ x) (hu : x < N^(a+1)) (hx' : x ≤ B)
    (logs : ArrayAt m d (N+1) (Nat.log 2)) :
    Runs m s B 40 (Nat.log 2 x) (highPartE i j l r a) := by
  have hp : N^a ≤ B := (Nat.pow_le_pow_right hn (by omega : a ≤ 4)).trans hb
  have hJ : a*J ≤ Nat.log 2 x := by
    have he : N^a = 2^(a*J) := by rw [hN, ← pow_mul, Nat.mul_comm J a]
    exact Nat.le_log_of_pow_le (by decide) (by rwa [← he])
  have hlog := log_block hN hx
  have hidx := digit_lt hn hu
  have hval : Nat.log 2 (x/N^a) ≤ B :=
    ((log_le _).trans (Nat.div_le_self ..)).trans hx'
  have hq := div_ok (slot_ok m r hr hx') (highPow_ok m s hn hl hp) (pow_pos hn a)
  have hread := index_ok hd hi logs hq (hidx.trans_le (Nat.le_succ _)) hval
  have hJB : J ≤ B := (show J ≤ a*J by nlinarith).trans (hJ.trans ((log_le _).trans hx'))
  have haB : a ≤ B := (show a ≤ a*J by nlinarith).trans (hJ.trans ((log_le _).trans hx'))
  have hmul := mul_ok (lit_ok m s haB) (slot_ok m j hj hJB)
    (hJ.trans ((log_le _).trans hx'))
  have hadd : a*J + Nat.log 2 (x/N^a) ≤ B := hlog.symm ▸ (log_le _).trans hx'
  rw [hlog]
  exact (add_ok hmul hread hadd).mono (by omega)

end BSV2.RAM.Lookup


