import BSV2.BundleCursor

/-! Constant-time computation of the references to the two earlier
table rows and the displacement of the concatenation. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
variable {n b d a f v i B : ℕ} {m s : Mem}

def jump (n v i : ℕ) := span n (part v i)+1
def offset (n v i : ℕ) := BSV2.Bundle.delta n (part v i) (exponent v (i+1))

theorem jump_le (h : Space n b d a f B) (hv : Legal n v i) :
    jump n v i ≤ (n+2)^2 := by
  have h₁ := h.params.2.1
  have h₂ : Boundary.tau (part v i) ≤ n := (Factors.count_le hv.pos _).trans hv.le
  have h₃ := Nat.mul_le_mul h₁ h₂
  unfold jump span
  nlinarith only [h₃,Nat.zero_le n]

namespace Cursor
variable (h : Cursor n b d a f v (i+1) B m s)
include h

theorem one : 1 ≤ B := by have := h.room.low; omega
theorem prev : Runs m s B 4 i prevIx := sub_ok h.R (lit_ok _ _ h.one)

theorem root : Runs m s B 10 (prime v (i+1)) primeE := by
  have hp := (prime_next h.good.2).1
  exact h.field h.R h.good.2 (by decide) (book_row h.book h.good.pos h.good.2).prime
    ((Nat.le_of_dvd h.good.pos (Nat.mem_primeFactors.mp hp).2.1).trans h.good.le)

theorem exponent_le : exponent v (i+1) ≤ n :=
  (Factors.exponent_le h.good.pos (part_after h.good.2).prime).le.trans h.good.le

theorem power : Runs m s B 10 (exponent v (i+1)) powerE :=
  h.field h.R h.good.2 (by decide) (book_row h.book h.good.pos h.good.2).exponent h.exponent_le

theorem upper : Runs m s B 12 (location a n v i) upperLoc :=
  h.address h.V h.prev h.good.prev

theorem lowerRun : Runs m s B 34 (location a n (lower v i) (down v i)) lowerLoc := by
  have D := div_ok h.V h.root (part_after h.good.2).prime.pos
  have Q := sub_ok h.R (eq_ok h.power (lit_ok _ _ h.one) h.one)
  have he : i+1-(if exponent v (i+1)=1 then 1 else 0) = down v i := by
    unfold down; split <;> omega
  rw [he] at Q
  exact h.address D Q h.good.down

theorem gap : Runs m s B 17 (jump n v i) jumpE := by
  have ht := h.room.params.2.1
  have hm := h.room.low
  have hj := (jump_le h.room h.good.prev).trans
    ((Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 6)).trans h.room.word)
  unfold jump span at hj
  have M := slot_ok m _ h.pitch (by omega : step n ≤ B)
  exact add_ok (mul_ok M (h.load_tau h.prev h.good.prev.2) (by omega)) (lit_ok _ _ h.one) hj

theorem scale {x : ℕ} (hx : x ≤ n) : x * jump n v i ≤ B := by
  calc
    _ ≤ (n+2)*(n+2)^2 := Nat.mul_le_mul (by omega) (jump_le h.room h.good.prev)
    _ = (n+2)^3 := (pow_succ' _ 2).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega : 0<n+2) (by decide : 3 ≤ 6)).trans h.room.word

theorem shift : Runs m s B 28 (offset n v i) (op .mul powerE jumpE) :=
  mul_ok h.power h.gap (h.scale h.exponent_le)

theorem reverse_shift :
    Runs m s B 19 (bits n * jump n v i) (op .mul (reg 12) jumpE) := by
  have hl := h.room.params.2.2.2.1
  exact mul_ok (slot_ok _ _ h.length (hl.trans ((Nat.le_add_right ..).trans h.room.low)))
    h.gap (h.scale hl)

end Cursor
end BSV2.RAM.Prefix
