import BSV2.GridRunKernel
import BSV2.LunaRateGridBounds

/-! Uniform numerical capacity for a visible nonempty grid. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Filter
open BSV2.Appendix.Gen.Emit
variable {p d : ℕ} {b : Family p d}

structure Capacity (F : Kernel (p^(d+1))) (c h : ℕ) (z : WideJob p d b) : Prop where
  ready : GridRunBounds b.D h z.val.P
  size : z.val.S ≤ (z.val.n+2)^c
  ticks : 2*clockAt z ≤ (z.val.n+2)^c
  level : ell z.val.n ≤ (z.val.n+2)^c
  time : F.price (points z) ≤ z.val.cold h
  length : F.words (points z) ≤ z.val.S
  cache : F.cache (points z) ≤ z.val.S
  paid : ∀ t, Bank.Paid (F.plan t (points z)) (ell z.val.n^2) (F.alpha z.val.n)
  positive : 0 < c

end BSV2.RAM.GridRun.Job.WideJob