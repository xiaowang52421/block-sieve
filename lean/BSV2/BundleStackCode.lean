import BSV2.BundleStack

/-! Exact cost for encoding a node and for multiplying a cofactor by
a run of copies of one prime. No variable exponentiation instruction. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n B b v D p i j k x r t a d z : ℕ} {m s : Mem} {u : Node} {e g f w : Expr}

def encode (w i c x : Expr) :=
  op .add i (op .mul w (op .add c (op .mul w x)))

theorem encode_ok (hb : pack n u ≤ B) (h : Runs m s B t (radix n) w)
    (hi : Runs m s B i u.level e) (hc : Runs m s B j u.tail g)
    (hx : Runs m s B k u.shift f) :
    Runs m s B (i+j+k+2*t+4) (pack n u) (encode w e g f) := by
  unfold pack at hb
  have hy := Nat.le_mul_of_pos_left (u.tail+radix n*u.shift) (radix_pos n)
  have he := add_ok hc (mul_ok h hx (by omega)) (by omega)
  exact (add_ok hi (mul_ok h he (by omega)) hb).mono (by omega)

def timesPow (i : ℕ) (g f : Expr) :=
  fold g f (op .mul (reg 0) (reg (i+2)))

theorem timesPow_ok (hx : s i = x) (hp : 0<x) (hb : x ≤ B)
    (hd : Runs m s B r d g) (ha : Runs m s B t a f) (he : a*x^d ≤ B) :
    Runs m s B (r+t+2+6*d) (a*x^d) (timesPow i g f) := by
  have hw (j : ℕ) (hj : j≤d) : a*x^j ≤ B :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hj)).trans he
  refine (fold_ok (t':=3) hd ha (result_le hd) (fun j => a*x^j) (by simp) ?_).mono
    (le_of_eq (by ring))
  intro j hj
  have S := slot_ok m 0 (s:=push (push s j) (a*x^j)) rfl (hw j hj.le)
  have X := slot_ok m (i+2) (s:=push (push s j) (a*x^j)) hx hb
  have H := hw (j+1) hj
  rw [pow_succ,← Nat.mul_assoc] at H ⊢
  exact mul_ok S X H

theorem Fit.prime_le (h : Fit n b v D p B) (hi : i < degree v) :
    prime v (i+1) ≤ n :=
  (Nat.le_of_dvd h.reg.pos (Nat.mem_primeFactors.mp (prime_next hi).1).2.1).trans h.reg.le

theorem Fit.exp_le (h : Fit n b v D p B) (hi : i < degree v) :
    exponent v (i+1) ≤ n :=
  (Factors.exponent_le h.reg.pos (part_after hi).prime).le.trans h.reg.le

theorem Fit.hop (h : Fit n b v D p B) (hu : Node.Sound n v u) (he : 0 < u.level) :
    Prefix.jump n v (u.level-1) ≤ n+1 := by
  have hh := hu.child false he (j:=0) (Nat.succ_pos _)
  have ht : span n (part v (u.level-1)) ≤ BSV2.Bundle.slots n := span_le hh.fits
  exact Nat.succ_le_succ (ht.trans (h.large.slots_le.trans
    ((height_le (Nat.sqrt_pos.mp h.large.sqrt_pos)).trans (Nat.sqrt_le_self _))))

def offspring (rev : Bool) :=
  encode (reg 1) (reg 2) (timesPow 5 (reg 0) (reg 3))
    (op .add (reg 4) (op .mul (if rev then op .sub (reg 6) (reg 0) else reg 0) (reg 7)))

def childRegs (s : Mem) (n v : ℕ) (u : Node) (addr : ℕ) :=
  frame s [radix n,u.level-1,u.tail,u.shift,prime v u.level,exponent v u.level,
    Prefix.jump n v (u.level-1),addr,Node.arity v u]

end BSV2.RAM.Packets
