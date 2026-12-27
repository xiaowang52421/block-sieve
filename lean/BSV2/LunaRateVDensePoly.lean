import BSV2.PolyFixedRegular

/-! The two quotient/remainder products have a uniform cost at twice the extension degree. -/
namespace BSV2.Appendix.Product.Tape.Fixed

open BSV2.ShortCost

theorem bits_double_le (e : ℕ) : bits (2*e) ≤ 2*bits e := by
  by_cases he : e = 0
  · simp [he,bits]
  · unfold bits
    rw [Nat.mul_comm 2 e, Nat.log_mul_base (by decide : 1 < 2) he]
    omega

theorem gate_reduce_le (e : ℕ) :
    gateLimit (2*e)+reduceLimit (2*e) ≤ (2:ℕ)^104*e*(bits e)^34 := by
  have hg : gateLimit (2*e) ≤ (2:ℕ)^102*e*(bits e)^34 := by
    calc
      _ = 2^67*(2*e)*(bits (2*e))^34 := rfl
      _ ≤ 2^67*(2*e)*(2*bits e)^34 := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_double_le e) _)
      _ = _ := by rw [mul_pow]; ring
  have he : 2*e ≤ 2*e*(bits e)^34 := Nat.le_mul_of_pos_right _ (pow_pos (bits_pos e) _)
  have hc : 3*(2:ℕ)^102+2 ≤ 2^104 := by
    rw [show (104:ℕ) = 102+2 by decide, pow_add]
    have hp : 2 ≤ (2:ℕ)^102 := (by decide : 2 ≤ (2:ℕ)^1) |>.trans
      (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 102))
    change 3*2^102+2 ≤ 2^102*4
    omega
  calc
    _ = 3*gateLimit (2*e)+2*e := by unfold reduceLimit; ring
    _ ≤ 3*(2^102*e*(bits e)^34)+2*e*(bits e)^34 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hg) he
    _ = (3*2^102+2)*e*(bits e)^34 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem gate_reduce_pow {e M : ℕ} (he : e ≤ 2^M) :
    gateLimit (2*e)+reduceLimit (2*e) ≤ (2:ℕ)^104*e*(M+1)^34 := by
  have hb : bits e ≤ M+1 := by
    unfold bits
    have h := Nat.log_mono_right (b:=2) he
    rw [Nat.log_pow (by decide : 1 < 2)] at h
    omega
  exact (gate_reduce_le e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))

end BSV2.Appendix.Product.Tape.Fixed
