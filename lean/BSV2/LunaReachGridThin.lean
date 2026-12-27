import BSV2.LunaReachGridPositions
import BSV2.GridRunKernel

/-! The starting support retains the input sparsity. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem startSet_thin (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    (startSet z rev j).card * 2^(heightJ z j) ≤ points z := by
  rw [startSet_card]
  exact z.val.size.sparse

end
end BSV2.RAM.GridRun.Job.WideJob
