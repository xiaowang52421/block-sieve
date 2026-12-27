import BSV2.LunaRateGridReachPlans
import BSV2.LunaRateGridLayer
import BSV2.LunaReachGen
import BSV2.LunaReachGridThin

/-! The cost of scanning a thin support in the actual grid program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter
open BSV2.RAM
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

theorem reachScan_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ j : ℕ, sparseJ z j → ∀ S : Finset (AddressAt z),
      S.card * 2^(heightJ z j) ≤ points z →
        (Row.reachScanCost (ratePlans z) (betaJ z j) S : ℝ) *
          (RAM.limit n : ℝ)^k * ((z.val.packs : ℝ)+1) ≤ 2*layerUnit F z j := by
  filter_upwards [Row.reachScan_limit_rate_eventually k,
    divisor_clock_sq_le_height_eventually b,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hn hd he
  intro F z hz j hs S hS
  subst n
  have ht := hn (rate_bounds F z he) (ratePlans z) (ratePlans_large z he (hd z rfl))
    (heightJ_le z j) hs.1 S hS
  rw [ratePlans_length] at ht
  have hu : (Row.reachScanCost (ratePlans z) (betaJ z j) S : ℝ) *
      (RAM.limit z.val.n : ℝ)^k * (z.val.P.r : ℝ) ≤ layerUnit F z j := by
    unfold layerUnit betaJ
    apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
    exact ht
  have hp' : (z.val.packs : ℝ)+1 ≤ 2*(z.val.P.r : ℝ) := by
    exact_mod_cast packs_succ_le_rows z
  have hpos : 0 ≤ (Row.reachScanCost (ratePlans z) (betaJ z j) S : ℝ) *
      (RAM.limit z.val.n : ℝ)^k := by positivity
  calc
    _ ≤ ((Row.reachScanCost (ratePlans z) (betaJ z j) S : ℝ) *
        (RAM.limit z.val.n : ℝ)^k) * (2*(z.val.P.r : ℝ)) :=
      mul_le_mul_of_nonneg_left hp' hpos
    _ = 2*((Row.reachScanCost (ratePlans z) (betaJ z j) S : ℝ) *
        (RAM.limit z.val.n : ℝ)^k * (z.val.P.r : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num)

theorem startSet_reachScan_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), sparseJ z j →
        (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) : ℝ) *
          (RAM.limit n : ℝ)^k * ((z.val.packs : ℝ)+1) ≤ 2*layerUnit F z j := by
  filter_upwards [reachScan_layerUnit_eventually (b:=b) k] with n hn
  intro F z hz rev j hs
  exact hn F z hz j hs (startSet z rev j) (startSet_thin z rev j)

end
end BSV2.RAM.GridRun.Job.WideJob
