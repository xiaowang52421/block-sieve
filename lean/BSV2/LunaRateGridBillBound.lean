import BSV2.LunaRateGridBill
import BSV2.GridRunFullCost

/-! Bound the selected branch and its startup. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section
private theorem select_bill_bound {c l d : ℕ} {P : Prop} [Decidable P] {U E : ℝ}
    (hu : 0 ≤ U) (hc : (c:ℝ)+1 ≤ U) (he : U ≤ E*U)
    (hl : ((l+1:ℕ):ℝ) ≤ 201*E*U) (hd : ¬P → (d:ℝ) ≤ 5*U) :
    ((c+(if P then l else d)+1:ℕ):ℝ) ≤ 202*E*U := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, Nat.cast_add, Nat.cast_one] at *
    calc
      _ = (c:ℝ) + ((l:ℝ)+1) := by ring
      _ ≤ U + 201*E*U := add_le_add (by linarith only [hc]) hl
      _ ≤ E*U + 201*E*U := add_le_add he (le_refl _)
      _ = _ := by ring
  · simp only [hp, ↓reduceIte, Nat.cast_add, Nat.cast_one] at *
    calc
      _ = ((c:ℝ)+1)+(d:ℝ) := by ring
      _ ≤ U+5*U := add_le_add hc (hd hp)
      _ = 6*U := by ring
      _ ≤ 202*(E*U) :=
        ((mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 202) hu).trans
          (mul_le_mul_of_nonneg_left he (by norm_num)))
      _ = _ := by ring

theorem layerBill_layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n) :
    ((layerBill F z j+1:ℕ):ℝ) ≤
      202*((ell z.val.n:ℝ)+1)^(b.D+8)*layerUnit F z j := by
  classical
  let U := layerUnit F z j
  let E := ((ell z.val.n:ℝ)+1)^(b.D+8)
  have hU : 1 ≤ U := layerUnit_one F z j z.val.size.large
  have hc : (z.val.cold 4:ℝ)+1 ≤ U :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast H_pos z.val.n :
      (1:ℝ) ≤ H z.val.n)).trans (layerUnit_cold F z j z.val.size.large)
  have hE : 1 ≤ E := by
    dsimp [E]
    exact one_le_pow₀ (by have := Nat.cast_nonneg (α:=ℝ) (ell z.val.n); linarith)
  have he : U ≤ E*U := le_mul_of_one_le_left (by linarith only [hU]) hE
  have hl : ((lapFee F z j+1:ℕ):ℝ) ≤ 201*E*U := by
    simpa only [E, U, mul_assoc] using (lapFee_layerUnit F z j)
  have hf (hs : ¬sparseJ z j) : (fullCost F 4 z:ℝ) ≤ 5*U :=
    fullCost_layerUnit F z j hd hs
  unfold layerBill
  simpa only [E, U, mul_assoc] using
    (select_bill_bound (P:=sparseJ z j) (c:=z.val.cold 4) (l:=lapFee F z j)
      (d:=fullCost F 4 z) (by linarith only [hU]) hc he hl hf)
theorem layerBill_layerUnit_pow (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n) :
    ((layerBill F z j+1:ℕ):ℝ) ≤
      202*(ell z.val.n:ℝ)^(2*(b.D+8))*layerUnit F z j := by
  have he : ((ell z.val.n:ℝ)+1) ≤ (ell z.val.n:ℝ)^2 := by
    have hh := z.val.size.large
    exact_mod_cast (show ell z.val.n+1 ≤ (ell z.val.n)^2 by nlinarith)
  have hp : ((ell z.val.n:ℝ)+1)^(b.D+8) ≤ (ell z.val.n:ℝ)^(2*(b.D+8)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) he _
  have hu : 0 ≤ layerUnit F z j := (by linarith only [layerUnit_one F z j z.val.size.large])
  exact (layerBill_layerUnit F z j hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hu)

end
end BSV2.RAM.GridRun.Job.WideJob






