import BSV2.LunaReachMachineWord

/-! A shift by at least the word width clears the word. -/
namespace BSV2.RAM.Machine

theorem wordOp_shl_large (x y : BitVec w) (h : w≤y.toNat) :
    (wordOp .shl x y).toNat = 0 := by
  simp only [wordOp,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _)

theorem wordOp_shr_large (x y : BitVec w) (h : w≤y.toNat) :
    (wordOp .shr x y).toNat = 0 := by
  simp only [wordOp,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (x.toFin.isLt.trans_le (Nat.pow_le_pow_right (by decide) h))

end BSV2.RAM.Machine
