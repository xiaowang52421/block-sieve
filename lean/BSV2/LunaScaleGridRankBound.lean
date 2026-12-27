import BSV2.LunaSelectGridTail

/-! The rank square fits the fixed power used to charge coordinate visits. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM Cost
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem rankAt_sq_bound (z : WideJob p d b) : (rankAt z)^2 ≤ RAM.limit z.val.n^14 := by
  have hr : rankAt z ≤ 2^(7*ell z.val.n^3) := z.val.size.rank
  calc
    _ ≤ (2^(7*ell z.val.n^3))^2 := Nat.pow_le_pow_left hr 2
    _ = _ := by unfold RAM.limit; rw [← pow_mul,← pow_mul]; congr 1; ring

end
end BSV2.RAM.GridRun.Job.WideJob

