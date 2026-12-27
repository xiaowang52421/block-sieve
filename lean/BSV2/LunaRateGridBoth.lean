import BSV2.LunaRateGridPassSum
import BSV2.LunaRateGridPiece
import BSV2.GridRunTourState

/-! Both signs of a sparse projection fit in the common piece allowance. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

theorem bothFee_le_pieceFee (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : sparseJ z j) : bothFee F 4 z v (betaJ z j) ≤ pieceFee F z j := by
  let E : ℝ := (ell z.val.n:ℝ)+1
  let U : ℝ := layerUnit F z j
  have hE : 1 ≤ E := by
    dsimp [E]
    have := Nat.cast_nonneg (α:=ℝ) (ell z.val.n)
    linarith
  have hU : 1 ≤ U := layerUnit_one F z j z.val.size.large
  have hE7 : E ≤ E^7 := calc
    _ = E*1 := by ring
    _ ≤ E*E^6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hE) (by linarith)
    _ = _ := by ring
  have htour (w : Request) : (tourFee F 4 z w (betaJ z j):ℝ) ≤ 4*E*U :=
    passes_total_layerUnit F w j hd hs
  have hboth : (bothFee F 4 z v (betaJ z j):ℝ) ≤ 8*E*U := calc
    _ = (tourFee F 4 z {v with neg:=false} (betaJ z j):ℝ) +
        (tourFee F 4 z {v with neg:=true} (betaJ z j):ℝ) := by
      simp only [bothFee, Nat.cast_add]
    _ ≤ 4*E*U + 4*E*U := add_le_add (htour _) (htour _)
    _ = _ := by ring
  have hp : 8*E*U ≤ (pieceFee F z j:ℝ) := calc
    _ ≤ (100*E^7)*U := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith
    _ ≤ (100*E^7)*(⌈U⌉₊:ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    _ = _ := by
      unfold pieceFee
      push_cast
      rfl
  exact_mod_cast hboth.trans hp

end
end BSV2.RAM.GridRun.Job.WideJob
