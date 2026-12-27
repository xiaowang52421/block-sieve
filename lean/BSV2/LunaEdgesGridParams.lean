import BSV2.LunaSelectGridEngine
import BSV2.LunaEdgesGridCharge

/-! Short clock and stride parameters are read from the live input header. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen
open Polynomial AdjoinRoot
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section

variable {p d : ℕ} {b : Family p d}

theorem stride_short (p d : ℕ) (b : Family p d) :
    Short (wideEnv p d b).toFrame (fun z => strideAt z) :=
  (Bound.identity (wideEnv p d b).control).mono (fun z => z.val.size.small)

theorem stride_calc (p d : ℕ) (b : Family p d) :
    Calc (wideEnv p d b) (fun z => strideAt z) :=
  (Read.reg 5 ((stride_short p d b).larger (wideEnv p d b).le)
    (fun _ => rfl)).calc

theorem clock_short (p d : ℕ) (b : Family p d) :
    Short (wideEnv p d b).toFrame (fun z => clockAt z) := by
  apply ((Bound.identity (wideEnv p d b).control).raised b.D).mono
  intro z
  have h : ell z.val.n ≤ limit z.val.n :=
    (Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (ell_linear _ (by decide : 1≤3)))
  exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
    (z.val.size.steps.trans (Nat.pow_le_pow_left h b.D))

theorem clock_calc (p d : ℕ) (b : Family p d) :
    Calc (wideEnv p d b) (fun z => clockAt z) :=
  (Read.reg 6 ((clock_short p d b).larger (wideEnv p d b).le)
    (fun _ => rfl)).calc

end
end BSV2.RAM.GridRun.Job.WideJob
