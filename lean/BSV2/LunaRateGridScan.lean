import BSV2.LunaRateGridReach
import BSV2.LunaRateGridScanFee
import BSV2.LunaReachGridInstallBudget

/-! Charge the actual per-layer bitmap scan and its candidate loop. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter Finset BSV2.RAM
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

omit [Fact p.Prime] in
theorem rate_prefix_charge_le (z : WideJob p d b) (β : ℕ) (S : Finset (AddressAt z))
    (i : ℕ) (hi : i < (ratePlans z).length) :
    (Row.prefixReach (ratePlans z) β S i).card * moveCount z β ≤
      Row.reachScanCost (ratePlans z) β S := by
  unfold Row.reachScanCost
  exact Finset.single_le_sum
    (f := fun j => (Row.prefixReach (ratePlans z) β S j).card * (axes z+1)^β)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem scanFee_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ j : ℕ, sparseJ z j → ∀ S : Finset (AddressAt z),
      S.card*2^(heightJ z j) ≤ points z → ∀ i : ℕ, i < (ratePlans z).length →
      ((scanFee z (betaJ z j) (Row.prefixReach (ratePlans z) (betaJ z j) S i)
        z.val.packs + 1 : ℕ) : ℝ) * (RAM.limit n : ℝ)^k ≤ 4*layerUnit F z j := by
  filter_upwards [reachScan_layerUnit_eventually (b:=b) k, Gen.limit_absorb (k+4),
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hr hl he
  intro F z hz j hs S hS i hi
  subst n
  have hsetup : points z * (RAM.limit z.val.n)^k ≤ z.val.cold 4 :=
    Job.grid_setup_below z.val hl
  have hp : 0 < points z := positive z
  have hbase : (points z+1)*(RAM.limit z.val.n)^k ≤ 2*z.val.cold 4 := calc
    _ ≤ (2*points z)*(RAM.limit z.val.n)^k :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2*(points z*(RAM.limit z.val.n)^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsetup
  have hc : (z.val.cold 4:ℝ) ≤ layerUnit F z j := by
    have h := layerUnit_cold F z j he
    have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
    have hm := mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (z.val.cold 4:ℝ)+1)
    linarith only [h,hm]
  have hbase' : ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k ≤ 2*layerUnit F z j := by
    have hh : ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k ≤ 2*(z.val.cold 4:ℝ) := by
      exact_mod_cast hbase
    linarith only [hh,hc]
  have hterm := rate_prefix_charge_le z (betaJ z j) S i hi
  have hnat : scanFee z (betaJ z j) (Row.prefixReach (ratePlans z) (betaJ z j) S i)
      z.val.packs+1 ≤ (points z+1) +
      Row.reachScanCost (ratePlans z) (betaJ z j) S * (z.val.packs+1) := calc
    _ = (points z+1) + ((Row.prefixReach (ratePlans z) (betaJ z j) S i).card *
      moveCount z (betaJ z j))*(z.val.packs+1) := by unfold scanFee; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hterm) _
  have hreal : (((scanFee z (betaJ z j)
      (Row.prefixReach (ratePlans z) (betaJ z j) S i) z.val.packs + 1) : ℕ) : ℝ) ≤
      ((points z+1:ℕ):ℝ) + (Row.reachScanCost (ratePlans z) (betaJ z j) S:ℝ) *
        ((z.val.packs:ℝ)+1) := by
    exact_mod_cast hnat
  have ht := hr F z rfl j hs S hS
  calc
    _ ≤ (((points z+1:ℕ):ℝ) + (Row.reachScanCost (ratePlans z) (betaJ z j) S:ℝ) *
        ((z.val.packs:ℝ)+1)) * (RAM.limit z.val.n:ℝ)^k :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k +
        (Row.reachScanCost (ratePlans z) (betaJ z j) S:ℝ) *
          (RAM.limit z.val.n:ℝ)^k * ((z.val.packs:ℝ)+1) := by ring
    _ ≤ 2*layerUnit F z j + 2*layerUnit F z j := add_le_add hbase' ht
    _ = _ := by ring

theorem startSet_scanFee_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), sparseJ z j → ∀ i : ℕ, i < (ratePlans z).length →
      ((scanFee z (betaJ z j)
        (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i)
        z.val.packs + 1 : ℕ) : ℝ) * (RAM.limit n : ℝ)^k ≤ 4*layerUnit F z j := by
  filter_upwards [scanFee_layerUnit_eventually (b:=b) k] with n hn
  intro F z hz rev j hs i hi
  exact hn F z hz j hs (startSet z rev j) (startSet_thin z rev j) i hi

end
end BSV2.RAM.GridRun.Job.WideJob

