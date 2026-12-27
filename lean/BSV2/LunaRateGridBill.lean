import BSV2.LunaRateGridPiece
import BSV2.LunaRateGridDepth
import BSV2.GridRunFullCost

/-! The whole lap and the selected branch of an actual layer. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

def lapFee (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ :=
  (2*clockAt z)*(pieceFee F z j+1)+pieceFee F z j

def layerBill (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ := by
  classical
  exact z.val.cold 4 + (if sparseJ z j then lapFee F z j else fullCost F 4 z)

theorem lapFee_layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) :
    ((lapFee F z j+1:ℕ):ℝ) ≤
      201*((ell z.val.n:ℝ)+1)^(b.D+8)*layerUnit F z j := by
  let E : ℝ := (ell z.val.n:ℝ)+1
  let U := layerUnit F z j
  have hU : 0 ≤ U := (by linarith only [layerUnit_one F z j z.val.size.large] : 0 ≤ U)
  have hd : (((2*clockAt z+1):ℕ):ℝ) ≤ E^(b.D+1) := by
    have he : 2 ≤ ell z.val.n := by
      have he' : 16000 ≤ ell z.val.n := z.val.size.large
      omega
    have hn := (clockAt_power z he).trans
      (Nat.pow_le_pow_left (Nat.le_add_right (ell z.val.n) 1) (b.D+1))
    dsimp [E]
    exact_mod_cast hn
  have hp : (((pieceFee F z j+1):ℕ):ℝ) ≤ 201*E^7*U := pieceFee_add_one_layerUnit F z j
  have heq : lapFee F z j + 1 = (2*clockAt z+1)*(pieceFee F z j+1) := by
    unfold lapFee
    ring
  change ((lapFee F z j+1:ℕ):ℝ) ≤ 201*E^(b.D+8)*U
  rw [heq, Nat.cast_mul]
  calc
    _ ≤ E^(b.D+1)*(201*E^7*U) := mul_le_mul hd hp (by positivity) (by positivity)
    _ = _ := by rw [show b.D+8 = (b.D+1)+7 by omega, pow_add]; ring

end
end BSV2.RAM.GridRun.Job.WideJob

