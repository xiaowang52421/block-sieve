import BSV2.LunaRateGridScan
import BSV2.LunaRateGridDepth

/-! Sum the charges of all scans in the actual section program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter Finset BSV2.RAM
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

def rateScanFee (z : WideJob p d b) (rev : Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ range (ratePlans z).length,
    (scanFee z (betaJ z j)
      (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i) z.val.packs + 1)

theorem rateScanFee_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), sparseJ z j →
        (rateScanFee z rev j : ℝ) * (RAM.limit n : ℝ)^k ≤ 4*layerUnit F z j := by
  filter_upwards [startSet_scanFee_layerUnit_eventually (b:=b) (k+1),
    ratePlans_length_le_limit_eventually b,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hs hl he
  intro F z hz rev j hj
  subst n
  have hl' : ((ratePlans z).length : ℝ) ≤ RAM.limit z.val.n := by
    exact_mod_cast hl z rfl
  have hu : 0 ≤ 4*layerUnit F z j := by
    have h := layerUnit_one F z j he
    linarith
  have hsum : (rateScanFee z rev j : ℝ) * (RAM.limit z.val.n : ℝ)^(k+1) ≤
      ((ratePlans z).length : ℝ)*(4*layerUnit F z j) := by
    unfold rateScanFee
    push_cast
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ range (ratePlans z).length, (4*layerUnit F z j) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [Nat.cast_add, Nat.cast_one] using
          (hs F z rfl rev j hj i (Finset.mem_range.mp hi))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlim : (0:ℝ) < RAM.limit z.val.n := by
    exact_mod_cast (show 0 < RAM.limit z.val.n from by unfold RAM.limit; positivity)
  apply le_of_mul_le_mul_right ?_ hlim
  calc
    _ = (rateScanFee z rev j : ℝ) * (RAM.limit z.val.n : ℝ)^(k+1) := by rw [pow_succ]; ring
    _ ≤ ((ratePlans z).length : ℝ)*(4*layerUnit F z j) := hsum
    _ ≤ (RAM.limit z.val.n : ℝ)*(4*layerUnit F z j) := mul_le_mul_of_nonneg_right hl' hu
    _ = _ := by ring

end
end BSV2.RAM.GridRun.Job.WideJob
