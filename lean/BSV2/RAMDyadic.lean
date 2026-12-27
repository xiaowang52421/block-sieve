import BSV2.DyadicSplit
import BSV2.RAMArgs
import BSV2.RAMArrays
import BSV2.RAMPlaneCode

/-! Arithmetic in a modulus computed by the program. -/
namespace BSV2.RAM
open Expr
variable {m s : Mem} {b B X t u v i j : ℕ} {a d e : Expr}

namespace Expr

def reduce2 (o : Op) (e a d : Expr) := op .mod (op o a d) e

variable [NeZero b] {p q : ZMod b}

theorem dynamic_add (hb : ModFits b B) (he : Runs m s B v b e)
    (ha : Runs m s B t p.val a) (hd : Runs m s B u q.val d) :
    Runs m s B (t+u+v+2) (p+q).val (reduce2 .add e a d) := by
  have h1 := ZMod.val_lt p
  have h2 := ZMod.val_lt q
  have h := add_ok ha hd (by unfold ModFits at hb; omega)
  rw [ZMod.val_add]
  exact (mod_ok h he (NeZero.pos b)).mono (by omega)

theorem dynamic_mul (hb : ModFits b B) (he : Runs m s B v b e)
    (ha : Runs m s B t p.val a) (hd : Runs m s B u q.val d) :
    Runs m s B (t+u+v+2) (p*q).val (reduce2 .mul e a d) := by
  have h := mul_ok ha hd ((Nat.mul_le_mul (ZMod.val_lt p).le (ZMod.val_lt q).le).trans
    (by unfold ModFits at hb; omega))
  rw [ZMod.val_mul]
  exact (mod_ok h he (NeZero.pos b)).mono (by omega)

end Expr

namespace DFT
open BSV2.Dyadic

def values (x : ℕ → Ring X) (i : ℕ) := (x i).val

structure Fit (X B : ℕ) : Prop where
  pos : 0<X
  arithmetic : ModFits (modulus X) B

theorem Fit.power (h : Fit X B) : 2^(2*X) ≤ B := by
  have hb := h.arithmetic
  unfold ModFits modulus at hb
  rw [two_mul,pow_add]
  exact (Nat.mul_le_mul (show 2^X ≤ 2^X+1 by omega) (show 2^X ≤ 2^X+1 by omega)).trans (by omega)

theorem Fit.period (h : Fit X B) : 2*X ≤ B :=
  Nat.lt_two_pow_self.le.trans h.power

theorem Fit.two (h : Fit X B) : 2 ≤ B := by have := h.period; have := h.pos; omega

def phaseWord (e d : Expr) := op .mod (op .shl (lit 1) d) e

theorem phaseWord_ok (h : Fit X B) (he : Runs m s B v (modulus X) e)
    (hd : Runs m s B t i d) (hi : i ≤ 2*X) :
    Runs m s B (t+v+3) ((2:Ring X)^i).val (phaseWord e d) := by
  have ha := exp_ok hd ((Nat.pow_le_pow_right (by decide : 0<2) hi).trans h.power)
  have hr := mod_ok ha he (NeZero.pos _)
  rw [← ZMod.val_natCast,Nat.cast_pow,Nat.cast_ofNat] at hr
  exact hr.mono (by omega)

def modWord (i : ℕ) := op .add (op .shl (lit 1) (reg i)) (lit 1)

theorem modWord_ok (m : Mem) (h : Fit X B) (he : s i = X) :
    Runs m s B 5 (modulus X) (modWord i) := by
  have := h.period
  have hx := slot_ok m _ he (show X ≤ B by omega)
  have hb := h.arithmetic.base
  exact add_ok (exp_ok hx ((Nat.le_succ _).trans hb)) (lit_ok _ _ (Nat.le_trans (by decide : 1 ≤ 2) h.two)) hb

end DFT
end BSV2.RAM
