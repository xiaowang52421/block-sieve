import BSV2.LunaRateGridScan
import BSV2.LunaReachGridFrontier

/-! The normal traversal allowance pays both the bitmap scan and the
fixed auxiliary work at each section. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter Finset
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

def visitsAt (z : WideJob p d b) (rev : Bool) (j i : ℕ) :=
  scanFee z (betaJ z j) (frontier z rev j i) z.val.packs

def allowanceAt (F : Kernel (p^(d+1))) (z : WideJob p d b) (rev : Bool) (j i : ℕ) :=
  visitsAt z rev j i + ⌈4*layerUnit F z j⌉₊

def rowFee (F : Kernel (p^(d+1))) (z : WideJob p d b) (rev : Bool) (j : ℕ) :=
  ∑ i ∈ range (sectionProgram z).length, (allowanceAt F z rev j i+1)

omit [Fact p.Prime] in
theorem visitsAt_zero (z : WideJob p d b) (rev : Bool) (j i : ℕ) :
    scanFee z (betaJ z j) (frontier z rev j i) 0 ≤ visitsAt z rev j i := by
  unfold visitsAt scanFee
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem allowanceAt_le_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), sparseJ z j →
      ∀ i : ℕ, i < (sectionProgram z).length →
        allowanceAt F z rev j i+1 ≤ 9*⌈layerUnit F z j⌉₊ := by
  filter_upwards [startSet_scanFee_layerUnit_eventually (b:=b) 0] with n hn
  intro F z hz rev j hs i hi
  subst n
  have hi' : i < (ratePlans z).length := by
    rw [ratePlans_length, ← sectionProgram_length]
    exact hi
  have hh : ((visitsAt z rev j i+1:ℕ):ℝ) ≤ 4*layerUnit F z j := by
    simpa only [visitsAt, frontier, pow_zero, mul_one] using (hn F z rfl rev j hs i hi')
  have hu := layerUnit_one F z j z.val.size.large
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*layerUnit F z j by linarith only [hu])
  have hceil : layerUnit F z j ≤ (⌈layerUnit F z j⌉₊:ℝ) := Nat.le_ceil _
  have ht : ((allowanceAt F z rev j i+1:ℕ):ℝ) ≤
      ((9*⌈layerUnit F z j⌉₊:ℕ):ℝ) := by
    unfold allowanceAt
    push_cast
    push_cast at hh
    linarith only [hh,hu,hc,hceil]
  exact_mod_cast ht

theorem rowFee_le_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Kernel (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), sparseJ z j →
        rowFee F z rev j ≤ (2*clockAt z)*(9*⌈layerUnit F z j⌉₊) := by
  filter_upwards [allowanceAt_le_eventually (b:=b)] with n hn
  intro F z hz rev j hs
  unfold rowFee
  calc
    _ ≤ ∑ _i ∈ range (sectionProgram z).length, (9*⌈layerUnit F z j⌉₊) := by
      exact sum_le_sum fun i hi => hn F z hz rev j hs i (mem_range.mp hi)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, sectionProgram_length]

end
end BSV2.RAM.GridRun.Job.WideJob

