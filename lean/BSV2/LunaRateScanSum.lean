import BSV2.LunaRateScanFee
import BSV2.LunaRateDepth
import BSV2.GenAddress

/-! The sum of the scans of all layers in the actual emitted program. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM SparseCount Filter Finset
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

def rateScanFee (z : WideJob p d b) (rev : Bool) (j : ℕ) : ℕ :=
  ∑ i ∈ range (ratePlans z).length,
    (scanFee z (betaJ z j)
      (Row.prefixReach (ratePlans z) (betaJ z j) (startSet z rev j) i) z.val.packs + 1)

theorem rateScanFee_layerUnit_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), F.alpha z.val.n ≤ 1 → sparseJ z j →
        (rateScanFee z rev j : ℝ) * (RAM.limit n : ℝ)^k ≤ 4*layerUnit F z j := by
  filter_upwards [scanFee_layerUnit_eventually (k+1),
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n hs he
  intro p d b hp F z hz rev j ha hj
  subst n
  have hl : (ratePlans z).length ≤ RAM.limit z.val.n := calc
    _ = 2*clockAt z := ratePlans_length z
    _ ≤ 2*clockAt z+1 := Nat.le_succ _
    _ ≤ (ell z.val.n)^5 := clockAt_power z he
    _ ≤ (ell z.val.n)^8 := Nat.pow_le_pow_right (ell_pos _) (by decide)
    _ ≤ H z.val.n := Boundary.ell_power_le_height rfl (by omega)
    _ ≤ RAM.limit z.val.n := Gen.limit_height _
  have hl' : ((ratePlans z).length : ℝ) ≤ RAM.limit z.val.n := by exact_mod_cast hl
  have hu : 0 ≤ 4*layerUnit F z j := by
    have h := layerUnit_one F z j he ha
    linarith
  have hsum :
      (rateScanFee z rev j : ℝ) * (RAM.limit z.val.n : ℝ)^(k+1) ≤
        ((ratePlans z).length : ℝ)*(4*layerUnit F z j) := by
    unfold rateScanFee
    push_cast
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ range (ratePlans z).length, (4*layerUnit F z j) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [Nat.cast_add, Nat.cast_one] using
          (hs F z rfl rev j ha hj i (Finset.mem_range.mp hi))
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
end BSV2.RAM.Main.Job.WideJob

