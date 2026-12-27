import BSV2.LunaRateGridPieceBound
import BSV2.LunaRateGridBillBound

/-! The sparse physical operations fit the common allowance beyond a
fixed threshold of the family. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

omit [Fact p.Prime] in
private theorem points_le_extent (z : WideJob p d b) : points z ≤ extent z := by
  have hr : 0 < rankAt z := z.val.rank_pos
  have hp : 0 < z.val.packs := by
    have h := z.val.many.trans_le (Boundary.chunk_cover _ (Boundary.lanes_pos (p^(d+1)) (H z.val.n)))
    exact Nat.pos_of_mul_pos_right h
  change points z ≤ z.val.packs * (points z * rankAt z)
  exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_left _ hp)

theorem pieceBound_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ j : ℕ, sparseJ z j → PieceBound F z j := by
  filter_upwards [allowanceAt_le_eventually (b:=b), rowFee_le_eventually (b:=b),
    divisor_clock_sq_le_height_eventually b] with n ha hr hd
  intro F z hz j hs
  subst n
  let U := ⌈layerUnit F z j⌉₊
  have hu : layerUnit F z j ≤ (U:ℝ) := Nat.le_ceil _
  have hext : extent z ≤ U := by
    have hh : (extent z:ℝ) ≤ layerUnit F z j := layerUnit_extent F z j z.val.size.large
    exact_mod_cast hh.trans hu
  have hls : z.val.layerSize ≤ U := hext
  have hpt : points z ≤ U := (points_le_extent z).trans hext
  have hc : z.val.cold 4 ≤ U := by
    have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
    have hm := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (z.val.cold 4:ℝ)+1 by positivity)
    have h := layerUnit_cold F z j z.val.size.large
    have hh' : (z.val.cold 4:ℝ) ≤ (U:ℝ) := by linarith only [hm,h,hu]
    exact_mod_cast hh'
  have hcoef : 10 ≤ 100*(ell z.val.n+1)^7 := by
    have h : 1 ≤ (ell z.val.n+1)^7 := Nat.pow_pos (by omega)
    omega
  have h10 : 10*U ≤ pieceFee F z j := Nat.mul_le_mul_right U hcoef
  have hentry (rev : Bool) : (z.val.cold 4+points z) + rowFee F z rev j ≤ lapFee F z j := by
    have h₁ : z.val.cold 4+points z ≤ pieceFee F z j := by omega
    have h₂ : rowFee F z rev j ≤ (2*clockAt z)*(pieceFee F z j+1) :=
      (hr F z rfl rev j hs).trans (Nat.mul_le_mul_left _ (by omega))
    unfold lapFee
    exact (Nat.add_le_add h₁ h₂).trans_eq (Nat.add_comm ..)
  refine ⟨?_, ?_, hentry, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro v
    exact bothFee_le_pieceFee F z v j (hd z rfl) hs
  · intro rev i hi
    have hh := ha F z rfl rev j hs i hi
    omega
  · omega

end
end BSV2.RAM.GridRun.Job.WideJob



