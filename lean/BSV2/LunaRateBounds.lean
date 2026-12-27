import BSV2.LunaRateScan
import BSV2.CodeCost

/-! Instantiate the sparse-count hypotheses using the live job dimensions. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b : ℕ} [Fact p.Prime]
variable {z : WideJob p d b}
noncomputable section

theorem rate_bounds (F : Provider (p^(d+1))) (z : WideJob p d b)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    SparseCount.Bounds (axes z) (H z.val.n) (ell z.val.n) (rankAt z) z.val.P.r
      (p^(d+1)) p 102 (F.alpha z.val.n)
      (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) (Coding.evalBudget p) := by
  refine ⟨H_pos _, by omega, height_lt _, axes_le z, ?_, ?_, ?_, Job.two p d,
    (Fact.out : p.Prime).two_le, ?_, ha, denseCap_law (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n), ?_⟩
  · exact ⟨_,rfl⟩
  · have h : 0 < z.val.U := z.val.rank_pos
    rw [rank_shift z] at h
    exact h
  · exact z.val.design.manyRows
  · unfold Provider.alpha
    exact le_add_of_nonneg_right (by positivity)
  · exact Coding.eval_law _ he (height_lt _) (by decide : 90 ≤ 102)

end
end BSV2.RAM.Main.Job.WideJob




