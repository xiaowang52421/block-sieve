import BSV2.LunaSpaceLayerTimeBasic

/-! Absorb the number of actual visits into a single layer unit. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

theorem lapFee_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    ((lapFee F z j + 1 : ℕ) : ℝ) ≤
      201 * ((ell z.val.n:ℝ)+1)^12 * layerUnit F z j := by
  have hu := layerUnit_one F z j he ha
  have he1 : (1:ℝ) ≤ (ell z.val.n:ℝ)+1 := by
    exact_mod_cast (Nat.le_add_left 1 (ell z.val.n))
  have hp : ((pieceFee F z j + 1 : ℕ):ℝ) ≤
      201 * ((ell z.val.n:ℝ)+1)^7 * layerUnit F z j := by
    push_cast
    have hp := pieceFee_layerUnit F z j he ha
    have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=7) he1) hu
    nlinarith only [hp,h]
  have hd : ((2*clockAt z+1 : ℕ):ℝ) ≤ ((ell z.val.n:ℝ)+1)^5 := by
    exact_mod_cast (clockAt_power z he).trans
      (Nat.pow_le_pow_left (Nat.le_add_right (ell z.val.n) 1) 5)
  have heq : lapFee F z j + 1 = (2*clockAt z+1)*(pieceFee F z j+1) := by
    unfold lapFee
    ring
  rw [heq,Nat.cast_mul]
  calc
    _ ≤ (((ell z.val.n:ℝ)+1)^5) *
        (201 * ((ell z.val.n:ℝ)+1)^7 * layerUnit F z j) :=
      mul_le_mul hd hp (by positivity) (by positivity)
    _ = _ := by ring

theorem layerBill_layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    ((layerBill F z j + 1 : ℕ):ℝ) ≤
      ((ell z.val.n:ℝ)+1)^15 * layerUnit F z j := by
  classical
  let E : ℝ := (ell z.val.n:ℝ)+1
  let U : ℝ := layerUnit F z j
  have hu : 1 ≤ U := layerUnit_one F z j he ha
  have hu0 : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 1).trans hu
  have hc : (z.val.cold 4 : ℝ)+1 ≤ U := by
    have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast (H_pos z.val.n)
    calc
      _ = ((z.val.cold 4 : ℝ)+1)*1 := by ring
      _ ≤ ((z.val.cold 4 : ℝ)+1)*(H z.val.n:ℝ) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ U := layerUnit_cold F z j he ha
  have hE : (202:ℝ) ≤ E := by
    dsimp [E]
    exact_mod_cast (show 202 ≤ ell z.val.n + 1 by omega)
  have hE1 : (1:ℝ) ≤ E := (by norm_num : (1:ℝ) ≤ 202).trans hE
  have hE3 : (202:ℝ) ≤ E^3 := (by norm_num : (202:ℝ) ≤ 202^3).trans
    (pow_le_pow_left₀ (by norm_num) hE 3)
  have hfac : 1+201*E^12 ≤ E^15 := calc
    _ ≤ 202*E^12 := by linarith only [one_le_pow₀ (n:=12) hE1]
    _ ≤ E^3*E^12 := mul_le_mul_of_nonneg_right hE3 (by positivity)
    _ = _ := by ring
  have h9 : (9:ℝ) ≤ E^15 := (by norm_num : (9:ℝ) ≤ 202^15).trans
    (pow_le_pow_left₀ (by norm_num) hE 15)
  change ((layerBill F z j + 1 : ℕ):ℝ) ≤ E^15 * U
  by_cases hs : sparseJ z j
  · have heq : layerBill F z j + 1 = z.val.cold 4 + (lapFee F z j + 1) := by
      simp [layerBill,hs,Nat.add_assoc]
    calc
      _ = (z.val.cold 4:ℝ) + ((lapFee F z j+1:ℕ):ℝ) := by rw [heq,Nat.cast_add]
      _ ≤ U + 201*E^12*U := add_le_add (by linarith only [hc])
        (lapFee_layerUnit F z j he ha)
      _ = (1+201*E^12)*U := by ring
      _ ≤ E^15*U := mul_le_mul_of_nonneg_right hfac hu0
  · have heq : layerBill F z j + 1 = z.val.cold 4 + 1 + fullCost F 4 z := by
      simp [layerBill,hs,Nat.add_assoc,Nat.add_comm]
    calc
      _ = ((z.val.cold 4:ℝ)+1) + (fullCost F 4 z:ℝ) := by rw [heq]; push_cast; rfl
      _ ≤ U + 8*U := add_le_add hc (fullCost_layerUnit F z j he ha hs)
      _ = 9*U := by ring
      _ ≤ E^15*U := mul_le_mul_of_nonneg_right h9 hu0

end
end BSV2.RAM.Main.Job.WideJob

