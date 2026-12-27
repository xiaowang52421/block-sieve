import BSV2.LunaRateReach
import BSV2.RAMEdgeScan
import BSV2.RAMWarmAbsorb

/-! A scan of one actual layer is charged to the total proposal count and
the cold address-table budget. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM SparseCount Filter Finset
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

private theorem prefix_charge_le {G : ℕ} {I : Fin G → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ps : List (Layer I)) (β : ℕ) (S : Finset (Address I))
    (i : ℕ) (hi : i < ps.length) :
    (Row.prefixReach ps β S i).card * (G+1)^β ≤ Row.reachScanCost ps β S := by
  unfold Row.reachScanCost
  exact Finset.single_le_sum (f := fun j => (Row.prefixReach ps β S j).card * (G+1)^β)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem scanFee_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), F.alpha z.val.n ≤ 1 → sparseJ z j →
      ∀ i : ℕ, i < (ratePlans z).length →
        ((scanFee z (betaJ z j)
          (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i)
          z.val.packs + 1 : ℕ) : ℝ) * (RAM.limit n : ℝ)^k ≤ 4*layerUnit F z j := by
  filter_upwards [reachScan_layerUnit_eventually k, Gen.limit_absorb (k+4),
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hr hl he
  intro p d b hp F z hz rev j ha hs i hi
  subst n
  have hsetup : points z * (RAM.limit z.val.n)^k ≤ z.val.cold 4 := by
    rw [number]
    exact Job.setup_below z.val hl
  have hpos : 0 < points z := by rw [number]; exact positive z
  have hbase : (points z+1)*(RAM.limit z.val.n)^k ≤ 2*z.val.cold 4 := calc
    _ ≤ (2*points z)*(RAM.limit z.val.n)^k :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2*(points z*(RAM.limit z.val.n)^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsetup
  have hc : (z.val.cold 4:ℝ) ≤ layerUnit F z j := by
    have h := layerUnit_cold F z j he ha
    have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
    have hm := mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (z.val.cold 4:ℝ)+1)
    linarith only [h,hm]
  have hbase' : ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k ≤ 2*layerUnit F z j := by
    have hh : ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k ≤ 2*(z.val.cold 4:ℝ) := by
      exact_mod_cast hbase
    linarith only [hh,hc]
  have hterm : (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i).card *
      moveCount z (betaJ z j) ≤
      Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) :=
    prefix_charge_le (ratePlans z) (betaJ z j) (startSet z rev j) i hi
  have hnat : scanFee z (betaJ z j)
      (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i) z.val.packs+1 ≤
      (points z+1) + Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j) *
        (z.val.packs+1) := calc
    _ = (points z+1) +
        ((Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i).card *
          moveCount z (betaJ z j))*(z.val.packs+1) := by unfold scanFee; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hterm) _
  have hreal : (((scanFee z (betaJ z j)
      (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i)
      z.val.packs + 1) : ℕ) : ℝ) ≤
      ((points z+1:ℕ):ℝ) +
        (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j):ℝ) *
          ((z.val.packs:ℝ)+1) := by
    exact_mod_cast hnat
  have ht := hr F z rfl rev j ha hs
  calc
    _ ≤ (((points z+1:ℕ):ℝ) +
        (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j):ℝ) *
          ((z.val.packs:ℝ)+1)) * (RAM.limit z.val.n:ℝ)^k :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ((points z+1:ℕ):ℝ) * (RAM.limit z.val.n:ℝ)^k +
        (Row.reachScanCost (ratePlans z) (betaJ z j) (startSet z rev j):ℝ) *
          (RAM.limit z.val.n:ℝ)^k * ((z.val.packs:ℝ)+1) := by ring
    _ ≤ 2*layerUnit F z j + 2*layerUnit F z j := add_le_add hbase' ht
    _ = _ := by ring

end
end BSV2.RAM.Main.Job.WideJob

