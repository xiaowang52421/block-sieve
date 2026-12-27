import BSV2.BundleScale

/-! The constant recursion depth, peak modulus, and per-slot weight
bound under the original ordinary-product threshold. -/
namespace BSV2.Bundle
open Finset BSV2.Dyadic RAM Radix
variable {n b v C B : ℕ}

def rounds (C : ℕ) := Nat.clog 2 C
def padded (C : ℕ) := 2^rounds C

theorem padded_ge (C : ℕ) : C ≤ padded C := Nat.le_pow_clog (by decide) _

theorem padded_le (hc : 0<C) : padded C ≤ 2*C := by
  by_cases hp : C=1
  · simp [hp,padded,rounds]
  have hp' : 1<C := by omega
  have hpos := Nat.clog_pos (by decide : 1<2) hp'
  have hh : 2^(Nat.clog 2 C).pred < C := Nat.pow_pred_clog_lt_self _ hp'
  calc
    _ = 2*2^(Nat.clog 2 C).pred := by rw [padded,rounds,← pow_succ',← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos hpos]
    _ ≤ 2*C := Nat.mul_le_mul_left _ hh.le

theorem depth_le (hc : C ≤ H n^30) : rounds C ≤ 30*h n := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,pow_mul]
  exact hc.trans (Nat.pow_le_pow_left (order_ge n) _)

theorem order_le (n : ℕ) : order n ≤ 2*H n := padded_le (height_pos n)

namespace Large

theorem sqrt_pos (l : Large n b) : 0<n.sqrt := by
  have hh := l.high
  by_contra! he
  simp [H,Nat.eq_zero_of_le_zero he] at hh

theorem modulus_le (l : Large n b) : modulus (order n) ≤ 4*n+1 := by
  have hp : 2^H n ≤ 2*n.sqrt := by
    rw [H,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ l.sqrt_pos.ne')
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (order_le n)
  rw [two_mul,pow_add] at hh
  unfold modulus
  apply Nat.succ_le_succ
  calc
    _ ≤ 2*n.sqrt*(2*n.sqrt) := hh.trans (Nat.mul_le_mul hp hp)
    _ = 4*(n.sqrt*n.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le n)

theorem arithmetic (l : Large n b) (hB : (n+2)^6 ≤ B) : DFT.Fit (order n) B := by
  have hh := l.modulus_le
  have hn : modulus (order n)+1 ≤ (n+2)^3 := by nlinarith [Nat.zero_le (n^3)]
  refine ⟨(height_pos _).trans_le (order_ge n),?_⟩
  unfold ModFits
  apply le_trans _ hB
  rw [show (n+2)^6 = ((n+2)^3)^2 by ring]
  exact (show _ ≤ (modulus (order n)+1)^2 by nlinarith).trans (Nat.pow_le_pow_left hn _)

theorem weight (l : Large n b) (ht : Boundary.tau v ≤ H n^30) (x : ℕ → ℕ)
    (hx : ∀ i ∈ v.divisors, x i ≤ b) :
    ∑ i ∈ v.divisors, x i ≤ H n^31 := by
  calc
    _ ≤ ∑ _i ∈ v.divisors, b := sum_le_sum hx
    _ = Boundary.tau v * b := by rw [sum_const,smul_eq_mul]; rfl
    _ ≤ H n^30*H n := Nat.mul_le_mul ht l.ring
    _ = _ := (pow_succ ..).symm

theorem strict (l : Large n b) : H n^62 < safe n := by
  have hl : H n < 2^ell n := Boundary.log_height rfl
  have hh := l.size
  calc
    _ < (2^ell n)^62 := Nat.pow_lt_pow_left hl (by decide)
    _ = 2^(ell n*62) := (pow_mul ..).symm
    _ ≤ safe n := Nat.pow_le_pow_right (by decide) (by omega : ell n*62 ≤ 63*ell n)

theorem light (l : Large n b) (ht : Boundary.tau v ≤ H n^30)
    [NeZero b] (f g : ℕ → ZMod b) :
    Light (base n) (safe n) v.divisors (fun i => (f i).val) (fun i => (g i).val) := by
  have fx := l.weight ht (fun i => (f i).val) (fun _ _ => (ZMod.val_lt _).le)
  have gy := l.weight ht (fun i => (g i).val) (fun _ _ => (ZMod.val_lt _).le)
  have h₁ := (Nat.pow_le_pow_right (height_pos n) (by decide : 31 ≤ 62)).trans_lt l.strict
  refine ⟨safe_room n,fx.trans_lt h₁,gy.trans_lt h₁,?_⟩
  exact (Nat.mul_le_mul fx gy).trans_lt (by rw [← pow_add]; exact l.strict)

end Large
end BSV2.Bundle
