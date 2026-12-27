import BSV2.GridRunProgram
import BSV2.LunaRateGridPaperProfile

/-! Expand the running-instance charge in the variables of the sparse
transform theorem. The address count, extension rank and number of arrays
are kept separate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost
variable {p d : ℕ} {b : Family p d}
noncomputable section

theorem paperTime_eq_min (α : ℝ) (k : ℕ) (z : WideJob p d b) :
    paperTime α k z =
      (ell z.val.n:ℝ)^k * (points z:ℝ) * (rankAt z:ℝ) * (z.val.P.r:ℝ) *
        min ((H z.val.n:ℝ)^α)
          (((H z.val.n:ℝ)/(1+(z.val.P.h:ℝ)))^(2*α)) / (H z.val.n:ℝ) := by
  unfold paperTime
  rw [SparseCount.target_eq_paper]
  ring

theorem mul_paperTime_eq_min (C α : ℝ) (k : ℕ) (z : WideJob p d b) :
    C * paperTime α k z =
      C * (ell z.val.n:ℝ)^k * (points z:ℝ) * (rankAt z:ℝ) * (z.val.P.r:ℝ) *
        min ((H z.val.n:ℝ)^α)
          (((H z.val.n:ℝ)/(1+(z.val.P.h:ℝ)))^(2*α)) / (H z.val.n:ℝ) := by
  rw [paperTime_eq_min]
  ring

theorem paperTime_eq_payload (α : ℝ) (k : ℕ) (z : WideJob p d b) :
    paperTime α k z =
      (ell z.val.n:ℝ)^k * (z.val.S:ℝ) * (rankAt z:ℝ) *
        min ((H z.val.n:ℝ)^α)
          (((H z.val.n:ℝ)/(1+(z.val.P.h:ℝ)))^(2*α)) / (H z.val.n:ℝ) := by
  have hs : (z.val.S:ℝ) = (points z:ℝ) * (z.val.P.r:ℝ) := by
    exact_mod_cast (show z.val.S = points z * z.val.P.r from rfl)
  rw [paperTime_eq_min, hs]
  ring

end
end BSV2.RAM.GridRun.Job.WideJob
