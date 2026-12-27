import BSV2.GridRunPassFee
import BSV2.LunaSpaceGridTourRequest
import BSV2.LunaRateGridLayer
import BSV2.LunaRateGridBranch

/-! Bound the actual request charges by the common layer unit. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter Finset
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}
noncomputable section

omit [Fact p.Prime] in
theorem scanBill_le_scalePacked (F : Kernel (p^(d+1))) (f : ℕ → ℕ → ℕ)
    (e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β)) :
    3*scanBill F z v ≤ SparseCount.scalePacked
      (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
      f (scores z v) (H z.val.n) (ell z.val.n) β i (rankAt z) z.val.P.r (p^(d+1)) p
      (chargeExponent b) := by
  have hs : scanWork (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
      (scores z v) (ell z.val.n) v.width p ≤
      SparseCount.group (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
        f (scores z v) (ell z.val.n) β i (rankAt z) p (chargeExponent b) := by
    rw [e.width]
    unfold SparseCount.group
    dsimp only
    exact Nat.le_add_left ..
  calc
    _ = v.groups*(3*scanWork
        (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
        (scores z v) (ell z.val.n) v.width p) := by unfold scanBill; ring
    _ ≤ v.groups*(3*SparseCount.group
        (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
        f (scores z v) (ell z.val.n) β i (rankAt z) p (chargeExponent b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by
      rw [hg]
      unfold groupCount blockCount SparseCount.scalePacked SparseCount.packed
      rw [e.width]
      rfl

theorem scanBill_layerUnit (F : Kernel (p^(d+1))) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : sparseJ z j) (e : AtScale z v (betaJ z j) i)
    (hg : v.groups = groupCount z (blockCount z v (betaJ z j))) :
    (scanBill F z v : ℝ) ≤ layerUnit F z j := by
  have hp := SparseCount.scalePacked_le (I:=(engine p d b).grid z)
    (rate_bounds F z z.val.size.large) (scores z v) (centered z v)
    (heightJ_le z j) hs.1 (divisor_clock_le z j hd hs.1) e.valid
  have hsc := scanBill_le_scalePacked F (Coding.evalBudget p) e hg
  have hsc' := (Nat.le_mul_of_pos_left (scanBill F z v) (by decide : 0 < 3)).trans hsc
  have hsc'' : (scanBill F z v : ℝ)*(H z.val.n : ℝ) ≤
      (SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n)
          (heightJ z j) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsc') (by positivity)).trans hp
  unfold layerUnit
  exact (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2 hsc''

theorem passFee_layerUnit (F : Kernel (p^(d+1))) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : sparseJ z j) (e : AtScale z v (betaJ z j) i)
    (hg : v.groups = groupCount z (blockCount z v (betaJ z j))) :
    (passFee F 4 z v : ℝ) ≤ 3*layerUnit F z j := by
  have hsam : samples z v ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  have hsam' : (samples z v : ℝ) ≤ 2*(H z.val.n : ℝ) := by exact_mod_cast hsam
  have ht := layerUnit_cold F z j z.val.size.large
  have hb := scanBill_layerUnit F j hd hs e hg
  have hm := mul_le_mul_of_nonneg_right hsam'
    (by positivity : 0 ≤ (z.val.cold 4:ℝ)+1)
  unfold passFee
  push_cast
  linarith only [ht,hb,hm]

end
end BSV2.RAM.GridRun.Job.WideJob

