import BSV2.DirectBranch

/-! Word instructions computing the packet scale and scratch split.
The logarithms are shared with the global preparation program. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open BSV2.Bundle renaming cap → packetCap, slots → packetSlots, limit → packetLimit
variable {n b B w : ℕ} {m s : Mem} {N E L A : Expr}

def capE (L E : Expr) := op .div L (fixedPower E 6)
def stepE (E : Expr) := op .add (op .mul (lit 8192) (fixedPower E 2)) (lit 1)
def bitsE (E : Expr) := op .mul (lit 64) E
def heightE (E : Expr) := op .sub E (lit 1)
def orderE (E : Expr) := op .shl (lit 1) (heightE E)
def radixE (N : Expr) := op .add (op .mul (lit 3) N) (lit 1)
def stackE (A N : Expr) := op .add A
  (op .add (op .mul (lit 8) N)
    (op .mul (op .mul (lit 240) (op .add N (lit 2))) (op .mul (lit 2) N)))

structure Scale (n b B : ℕ) : Prop where
  large : Large n b
  word : (n+2)^6 ≤ B

namespace Scale
variable (hS : Scale n b B)
include hS

theorem limits :
    H n ≤ n ∧ n+2 ≤ B ∧ 3*n+1 ≤ B ∧ 0<n ∧ 8192 ≤ B ∧ ell n^6≤H n ∧ ell n≤H n := by
  have h := hS.large
  have hi := h.size
  have hn := Nat.sqrt_pos.mp h.sqrt_pos
  have hh := (height_le hn).trans (Nat.sqrt_le_self n)
  have hw := low hS.word
  unfold radix at hw
  have hl := Boundary.cap_domain (H:=H n) (ell:=ell n) rfl (by omega)
  have he : ell n^2 ≤ ell n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 8192 ≤ ell n^2 := by nlinarith
  have h' : ell n ≤ ell n^2 := Nat.le_self_pow (by decide) _
  omega

theorem scale_values (hl : Runs m s B 1 (H n) L) (he : Runs m s B 1 (ell n) E) :
    Runs m s B 15 (packetCap n) (capE L E) ∧ Runs m s B 9 (step n) (stepE E) ∧
    Runs m s B 3 (bits n) (bitsE E) ∧ Runs m s B 4 (h n) (heightE E) ∧
    Runs m s B 6 (order n) (orderE E) := by
  have hu := hS.limits
  have hh := hS.large
  have hx : 0<ell n := Nat.succ_pos _
  have hs := hh.step_le.trans (hh.slots_le.trans hu.1)
  have hb : bits n < base n := Nat.lt_two_pow_self
  have hv := hh.base_le.trans (hh.table_size.trans (Nat.sqrt_le_self n))
  have ho := order_le n
  have hk : ell n^2 ≤ ell n^6 := Nat.pow_le_pow_right hx (by decide)
  have P := fixedPower_ok he hx (by omega : ell n^6≤B)
  have Q := fixedPower_ok he hx (by omega : ell n^2≤B)
  have O := lit_ok m s (by omega : 1≤B)
  have Y : Runs m s B 4 (h n) (heightE E) := by
    have H := sub_ok he O
    rw [← h_eq,Nat.add_sub_cancel] at H
    exact H
  unfold step Boundary.stride at hs
  exact ⟨div_ok hl P (Nat.pow_pos hx),
    add_ok (mul_ok (lit_ok m s (by omega : 8192≤B)) Q (by omega)) O (by omega),
    mul_ok (lit_ok m s (by omega : 64≤B)) he (by change bits n≤B; omega),
    Y,exp_ok Y (by change order n≤B; omega)⟩

theorem addresses (hw : w+scratchSize n ≤ B)
    (ha : Runs m s B 1 w A) (hn : Runs m s B 1 n N) :
    Runs m s B 5 (radix n) (radixE N) ∧ Runs m s B 15 (stackBase n w) (stackE A N) := by
  have hh := hS.limits
  have hp : 0<2*n := by omega
  have ht := Nat.le_mul_of_pos_right (240*(n+2)) hp
  change w+(8*n+240*(n+2)*(2*n)+room n) ≤ B at hw
  have M := lit_ok m s (by omega : 2≤B)
  have R := add_ok (mul_ok (lit_ok m s (by omega : 3≤B)) hn (by omega))
    (lit_ok m s (by omega : 1≤B)) (by omega)
  have U := mul_ok (lit_ok m s (by omega : 240≤B)) (add_ok hn M (by omega)) (by omega)
  have V := mul_ok U (mul_ok M hn (by omega)) (by omega)
  have G := mul_ok (lit_ok m s (by omega : 8≤B)) hn (by omega)
  exact ⟨R,add_ok ha (add_ok G V (by omega)) (by omega)⟩

end Scale
end BSV2.RAM.Packets
