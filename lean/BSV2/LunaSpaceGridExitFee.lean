import BSV2.LunaSpaceGridExitRequest
import BSV2.LunaRateGridPassSum
import BSV2.GridRunTourState

/-! The two signed interval requests obey the same layer charge. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary BSV2.SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

theorem projectionFee_le (F : Kernel (p^(d+1))) (z : WideJob p d b)
    (j loc lo hi r : ℕ) (rev : Bool)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n) (hs : sparseJ z j) :
    (bothFee F 4 z (projectRequest z loc lo hi r rev) (betaJ z j) : ℝ) ≤
      8*((ell z.val.n:ℝ)+1)*layerUnit F z j := by
  have ht (v : Request) : (tourFee F 4 z v (betaJ z j) : ℝ) ≤
      4*((ell z.val.n:ℝ)+1)*layerUnit F z j := passes_total_layerUnit F v j hd hs
  calc
    _ = (tourFee F 4 z {(projectRequest z loc lo hi r rev) with neg:=false} (betaJ z j):ℝ) +
        (tourFee F 4 z {(projectRequest z loc lo hi r rev) with neg:=true} (betaJ z j):ℝ) := by
      simp only [bothFee,Nat.cast_add]
    _ ≤ 4*((ell z.val.n:ℝ)+1)*layerUnit F z j +
        4*((ell z.val.n:ℝ)+1)*layerUnit F z j := add_le_add (ht _) (ht _)
    _ = _ := by ring

end
end BSV2.RAM.GridRun.Job.WideJob
