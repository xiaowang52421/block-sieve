import BSV2.RAMOverlap
import BSV2.BoundarySizes
import BSV2.RAMScale

/-! Word parameters for mixed-radix divisor packets. The transform
length parameter is rounded up to a power of two. -/
namespace BSV2.Bundle
open Finset
variable {n b W X B : ℕ}

def cap (n : ℕ) := Boundary.packetCap (H n) (ell n)
def step (n : ℕ) := Boundary.stride (ell n)
def slots (n : ℕ) := step n * cap n
def bits (n : ℕ) := 64*ell n
def base (n : ℕ) := 2^bits n
def safe (n : ℕ) := 2^(63*ell n)
def h (n : ℕ) := Nat.clog 2 (H n)
def order (n : ℕ) := 2^h n
def limit (n : ℕ) := base n ^ slots n

structure Large (n b : ℕ) : Prop where
  size : 256 ≤ ell n
  positive : 2 ≤ b
  ring : b ≤ H n

theorem h_eq (n : ℕ) : h n+1 = ell n := rfl
theorem step_pos (n : ℕ) : 0 < step n := Nat.succ_pos _
theorem base_pos (n : ℕ) : 0 < base n := by unfold base; positivity
theorem order_ge (n : ℕ) : H n ≤ order n := Nat.le_pow_clog (by decide) _
theorem height_pos (n : ℕ) : 0 < H n := Nat.succ_pos _
theorem safe_room (n : ℕ) : 2*safe n ≤ base n := by
  have he : 0 < ell n := Nat.succ_pos _
  rw [base,bits,safe,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Large

theorem high (l : Large n b) : 2048 ≤ H n := Boundary.big_height (ell:=ell n) rfl (by have := l.size; omega)

theorem cap_pos (l : Large n b) : 0 < cap n :=
  Boundary.packetCap_pos (Boundary.cap_domain (ell:=ell n) rfl (by have := l.size; omega)) (Nat.succ_pos _)

theorem slots_pos (l : Large n b) : 0 < slots n := Nat.mul_pos (step_pos n) l.cap_pos

theorem packed (l : Large n b) : 4*(bits n*slots n) ≤ H n := by
  have he := l.size
  have he' : 1 ≤ ell n := by omega
  have hs : step n ≤ 8193*ell n^2 := Boundary.stride_le he'
  have hc : cap n * ell n^6 ≤ H n := Nat.div_mul_le_self _ _
  have h₃ : 4*64*8193 ≤ ell n^3 :=
    le_trans (by decide : 4*64*8193 ≤ 256^3) (Nat.pow_le_pow_left he _)
  calc
    _ ≤ 4*(64*ell n*(8193*ell n^2*cap n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs))
    _ = (4*64*8193)*(cap n*ell n^3) := by ring
    _ ≤ ell n^3*(cap n*ell n^3) := Nat.mul_le_mul_right _ h₃
    _ = cap n*ell n^6 := by ring
    _ ≤ _ := hc

theorem packed_square (l : Large n b) (hw : W ≤ slots n) :
    base n^(2*W) ≤ 2^order n := by
  have ht := l.packed
  have ho := order_ge n
  have h₁ := Nat.mul_le_mul_left (bits n) hw
  rw [base,← pow_mul,show bits n*(2*W) = 2*(bits n*W) by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem table_size (l : Large n b) : limit n ≤ n.sqrt := by
  have ht := l.packed
  have hh := l.high
  have hn : n.sqrt ≠ 0 := by
    intro he
    simp [H,he] at hh
  rw [limit,base,← pow_mul]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (Nat.pow_log_le_self 2 hn)
  unfold H at ht hh
  omega

theorem step_le (l : Large n b) : step n ≤ slots n := Nat.le_mul_of_pos_right _ l.cap_pos

theorem slots_le (l : Large n b) : slots n ≤ H n := by
  have h₀ : 0 < bits n := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have := Nat.le_mul_of_pos_left (slots n) h₀
  have := l.packed
  omega

theorem base_le (l : Large n b) : base n ≤ limit n := Nat.le_self_pow l.slots_pos.ne' _

end Large
end BSV2.Bundle
