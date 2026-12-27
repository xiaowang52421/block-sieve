import BSV2.PolyTapeBase

/-! Uniform rectangular width and an explicit polynomial clock for short products. -/
namespace BSV2.Appendix.Product.Tape
open ShortCost
noncomputable section

def width (U : ℕ) : ℕ := 2*(2^32*1*U*(bits U)^32)
def depth (U : ℕ) : ℕ := bits U*(bits U+2)

theorem self_le_work (hl : l=2 ∨ l=3) (u : ℕ) : u ≤ work l 1 hl u := by
  by_cases hu : 32 < bits u
  · rw [work_large hl 1 hu]
    have h := Nat.le_mul_of_pos_right u (bits_pos u)
    simp only [one_mul]
    omega
  · rw [work_small hl 1 (by omega), one_mul]
    exact Nat.le_self_pow (by decide) _

theorem rows_work_le (hl : l=2 ∨ l=3) (U i : ℕ) :
    Product.rows l 1 U i * work l 1 hl (Product.size l U i) ≤ work l 1 hl U := by
  induction i with
  | zero => simp only [Product.rows, Product.size, one_mul, le_refl]
  | succ i ih =>
    by_cases hi : 32 < bits (Product.size l U i)
    · rw [Product.rows_large 1 hi, Product.size_large hi]
      calc
        _ = Product.rows l 1 U i *
            (radix l (Product.size l U i) * work l 1 hl (degree l (Product.size l U i))) :=
          mul_assoc ..
        _ ≤ Product.rows l 1 U i * work l 1 hl (Product.size l U i) := by
          apply Nat.mul_le_mul_left
          rw [work_large hl 1 hi]
          exact Nat.le_add_right ..
        _ ≤ _ := ih
    · rw [Product.rows_small 1 (by omega), Product.size_small (by omega)]
      exact ih

theorem width_bound (hl : l=2 ∨ l=3) (hU : 0<U) (i : ℕ) :
    Product.rows l 1 U i * (2*Product.size l U i) ≤ width U := by
  have hi := (Product.size_bound hl hU i).1
  have h := (Nat.mul_le_mul_left (Product.rows l 1 U i)
    (self_le_work hl (Product.size l U i))).trans (rows_work_le hl U i)
  have h' := (Nat.mul_le_mul_left 2 h).trans
    (Nat.mul_le_mul_left 2 (work_le hl 1 U))
  unfold width
  calc
    _ = 2*(Product.rows l 1 U i * Product.size l U i) := by ring
    _ ≤ _ := h'

theorem input_le (_hU : 0<U) : 2*U ≤ width U := by
  have hb : 0 < (bits U)^32 := pow_pos (bits_pos U) _
  have hc : 0 < (2:ℕ)^32*1 := by positivity
  unfold width
  apply Nat.mul_le_mul_left
  exact (Nat.le_mul_of_pos_left U hc).trans (Nat.le_mul_of_pos_right _ hb)

theorem gate_bound (U : ℕ) :
    width U * (3*depth U*6 + 2*(2^32)) ≤ (2:ℕ)^67*U*(bits U)^34 := by
  have hb : 1 ≤ bits U := bits_pos U
  have hd : depth U ≤ 3*(bits U)^2 := by
    unfold depth
    calc
      _ ≤ bits U * (3*bits U) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hc : 54 + 2*(2:ℕ)^32 ≤ 2^34 := by
    have h : 54 ≤ (2:ℕ)^32 := (by decide : 54 ≤ (2:ℕ)^6) |>.trans
      (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 32))
    rw [show (34:ℕ)=32+2 by decide, pow_add]
    have hp : 0 < (2:ℕ)^32 := by positivity
    change 54+2*2^32 ≤ 2^32*4
    omega
  have hbr : 3*depth U*6 + 2*(2^32) ≤ 2^34*(bits U)^2 := by
    calc
      _ ≤ 3*(3*(bits U)^2)*6 + 2*2^32 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) _
      _ = 54*(bits U)^2 + 2*2^32 := by ring
      _ ≤ (54+2*2^32)*(bits U)^2 := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos (bits_pos U) _)) _
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  calc
    _ ≤ width U * (2^34*(bits U)^2) := Nat.mul_le_mul_left _ hbr
    _ = _ := by unfold width; ring

end
end BSV2.Appendix.Product.Tape

