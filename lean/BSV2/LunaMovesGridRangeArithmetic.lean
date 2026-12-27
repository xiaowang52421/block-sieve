import BSV2.BoundarySizes
import BSV2.RAMScale

/-! Elementary height and word-size estimates. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Boundary
noncomputable section

theorem lanes_height_all (q n : ℕ) (hq : 2 ≤ q) : Boundary.lanes q (H n) ≤ H n := by
  by_cases h : 8 * slotBits q ≤ H n
  · exact lanes_le_height hq h
  have he : H n / (8 * slotBits q) = 0 := Nat.div_eq_of_lt (by omega)
  change 2 ^ (Nat.log 2 (H n / (8 * slotBits q))) ≤ H n
  rw [he]
  change 1 ≤ H n
  unfold H
  omega

theorem height_wordBits (n c : ℕ) : c * H n ≤ RAM.wordBits n c := by
  unfold RAM.wordBits H
  rw [Nat.mul_comm (Nat.log 2 (n + 2) + 1) c]
  exact Nat.mul_le_mul_left c (Nat.succ_le_succ (Nat.log_mono_right (by
    exact (Nat.sqrt_le_self n).trans (by omega : n ≤ n+2))))

end
end BSV2.RAM.GridRun.Job.WideJob

