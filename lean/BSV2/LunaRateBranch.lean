import BSV2.LunaRateDepth
import BSV2.BoundarySizes

/-! The clock divisor fits in the sparse input height on the large branch. -/
namespace BSV2.RAM.Main.Job.WideJob
open Cost SparseCount
variable {p d b h : ℕ} [Fact p.Prime]
noncomputable section

theorem divisor_clock_sq_le_height (z : WideJob p d b) (he : 16000 ≤ ell z.val.n) :
    (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n := by
  let m := ell z.val.n
  let a := (m-2)/2
  have hm : 16000 ≤ m := he
  have ha : 64 ≤ a := by dsimp [a]; omega
  have ha' : m ≤ 3*a := by dsimp [a]; omega
  have ha'' : 7000 ≤ a := by dsimp [a]; omega
  have hc : 2*clockAt z+1 ≤ m^5 := clockAt_power z he
  have hd : divisor (2*clockAt z) m ≤ a^8 := calc
    _ = 64*(2*clockAt z+1)*m := rfl
    _ ≤ 64*m^5*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = 64*m^6 := by ring
    _ ≤ 64*(3*a)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' 6)
    _ = (64*3^6)*a^6 := by rw [mul_pow]; ring
    _ ≤ a^2*a^6 := Nat.mul_le_mul_right _
      ((by decide : 64*3^6 ≤ 7000^2).trans (Nat.pow_le_pow_left ha'' 2))
    _ = _ := by rw [← pow_add]
  have hs : (a^8)^2 ≤ 2^(ell z.val.n-2) := calc
    _ ≤ (2^a)^2 := Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Boundary.ell_eighth_power a ha)) 2
    _ = 2^(a*2) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [a,m]; omega)
  exact (Nat.pow_le_pow_left hd 2).trans (hs.trans (H_lower _))

theorem divisor_clock_le (z : WideJob p d b) (he : 16000 ≤ ell z.val.n)
    (hh : H z.val.n < h^2) : divisor (2*clockAt z) (ell z.val.n) ≤ h := by
  by_contra! hc
  have hp := Nat.pow_le_pow_left hc.le 2
  have hs := divisor_clock_sq_le_height z he
  omega

end
end BSV2.RAM.Main.Job.WideJob

