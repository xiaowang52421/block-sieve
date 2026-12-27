import BSV2.LunaRateGridLayer

/-! An integral allowance for each physical operation of a sparse layer. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

def pieceFee (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℕ :=
  100 * (ell z.val.n+1)^7 * ⌈layerUnit F z j⌉₊

theorem pieceFee_layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) :
    (pieceFee F z j : ℝ) ≤ 200*((ell z.val.n:ℝ)+1)^7*layerUnit F z j := by
  have hu := layerUnit_one F z j z.val.size.large
  have hc := Nat.ceil_lt_add_one (show 0 ≤ layerUnit F z j by linarith only [hu])
  unfold pieceFee
  push_cast
  calc
    _ ≤ (100*((ell z.val.n:ℝ)+1)^7)*(2*layerUnit F z j) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc,hu]) (by positivity)
    _ = _ := by ring

theorem pieceFee_add_one_layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) :
    ((pieceFee F z j + 1 : ℕ):ℝ) ≤ 201*((ell z.val.n:ℝ)+1)^7*layerUnit F z j := by
  have hu := layerUnit_one F z j z.val.size.large
  have he : (1:ℝ) ≤ (ell z.val.n:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (ell z.val.n); linarith
  have hp : (1:ℝ) ≤ ((ell z.val.n:ℝ)+1)^7 * layerUnit F z j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) hu
  push_cast
  calc
    _ ≤ 200*((ell z.val.n:ℝ)+1)^7*layerUnit F z j + 1 :=
      add_le_add_left (pieceFee_layerUnit F z j) _
    _ ≤ 200*((ell z.val.n:ℝ)+1)^7*layerUnit F z j +
        ((ell z.val.n:ℝ)+1)^7 * layerUnit F z j := add_le_add_right hp _
    _ = _ := by ring

end
end BSV2.RAM.GridRun.Job.WideJob
