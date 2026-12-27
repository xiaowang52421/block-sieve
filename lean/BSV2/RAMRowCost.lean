import BSV2.RAMRowFetch
import BSV2.GenStart
import BSV2.FrontCost

/-! The complete row array, including an incomplete row group
at every level, occupies only a constant times the resolution. -/
namespace BSV2.RAM.RowMem
open Wave Boundary Planes Cost
variable {n S b p d L B : ℕ} {P : Layout S}

def factor (b : ℕ) := 4224*slotBits b

theorem count_bound (hb : 2 ≤ b) (h : H n ≤ P.r) (hm : P.e*P.r*P.N ≤ 33*S) :
    count n P (lanes b (H n)) ≤ factor b*S := by
  let l := lanes b (H n)
  have h₁ : H n+3 ≤ 4*(16*slotBits b*l) := by
    have := H_pos n
    have hh : H n ≤ 16*slotBits b*l := lanes_lower hb _
    omega
  have h₂ : chunks P.r l*l ≤ 2*P.r := chunk_double ((lanes_height _ _).trans h)
  calc
    count n P l ≤ 4*(16*slotBits b*l)*chunks P.r l*P.N*P.e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁))
    _ = 64*slotBits b*(chunks P.r l*l)*P.N*P.e := by ring
    _ ≤ 64*slotBits b*(2*P.r)*P.N*P.e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂))
    _ = 128*slotBits b*(P.e*P.r*P.N) := by ring
    _ ≤ 128*slotBits b*(33*S) := Nat.mul_le_mul_left _ hm
    _ = factor b*S := by unfold factor; ring

theorem fields (hm : P.e*P.r*P.N ≤ 33*S) :
    P.e ≤ 33*S ∧ P.r ≤ 33*S ∧ P.N ≤ 33*S := by
  have hr := P.lanesPos
  have he := P.rankPos
  have hk := P.periodPos
  have hu := (Nat.le_mul_of_pos_right _ hk).trans hm
  exact ⟨(Nat.le_mul_of_pos_right _ hr).trans hu,(Nat.le_mul_of_pos_left _ he).trans hu,
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos he hr)).trans hm⟩

variable [Fact p.Prime]

theorem row_limit (h : Seed.Ready p n L S) (hb : 2 ≤ b) :
    count n h.layout (lanes b (H n)) ≤ factor b*n.sqrt :=
  (count_bound hb (padded_rows (h.design 0)) (h.design 0).lengthHi).trans
    (Nat.mul_le_mul_left _ h.resolution.2.1)

theorem row_fits (h : Seed.Ready p n L S) (hb : 2 ≤ b) (hn : factor b ≤ n) :
    count n h.layout (lanes b (H n)) ≤ Recovery.gap n := by
  apply (row_limit h hb).trans
  apply (Nat.mul_le_mul hn (Nat.sqrt_le_self n)).trans
  rw [← pow_two]
  exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2≤4))

end BSV2.RAM.RowMem
