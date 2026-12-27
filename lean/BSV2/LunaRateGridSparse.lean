import BSV2.GridRunKernel
import BSV2.CodeCost

/-! Sparse-count bounds for the actual dimensions of a general grid job. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

theorem rate_bounds (F : Kernel (p^(d+1))) (z : WideJob p d b) (he : 16000 ≤ ell z.val.n) :
    SparseCount.Bounds (axes z) (H z.val.n) (ell z.val.n) (rankAt z) z.val.P.r
      (p^(d+1)) p (chargeExponent b) (F.alpha z.val.n)
      (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
      (Coding.evalBudget p) := by
  refine ⟨H_pos _,by omega,height_lt _,axes_le z,z.val.size.pad,
    z.val.rank_pos,z.val.size.many,Job.two p d,(Fact.out : p.Prime).two_le,
    F.lower,F.upper,denseCap_law (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n),?_⟩
  exact Coding.eval_law _ he (height_lt _) (by unfold chargeExponent; omega)

end
end BSV2.RAM.GridRun.Job.WideJob
