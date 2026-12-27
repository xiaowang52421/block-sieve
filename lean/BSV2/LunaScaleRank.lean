import BSV2.LunaScaleCount

/-! Bound the square of the extension rank by the preparatory word limit. -/
namespace BSV2.RAM.Main.Job.WideJob
open Cost
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem rankAt_sq_bound (z : WideJob p d b) : (rankAt z)^2 ≤ RAM.limit z.val.n^14 := by
  have hr : rankAt z ≤ 2^(7*ell z.val.n^3) :=
    (rank_shift z).symm.le.trans (z.val.design.small_rank.trans (rank_cap z.val.ok.smooth))
  calc
    _ ≤ (2^(7*ell z.val.n^3))^2 := Nat.pow_le_pow_left hr 2
    _ = _ := by unfold RAM.limit; rw [← pow_mul,← pow_mul]; congr 1; ring

end
end BSV2.RAM.Main.Job.WideJob
