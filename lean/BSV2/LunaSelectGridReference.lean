import BSV2.LunaSelectGridSteps
import BSV2.GridRunRequest

/-! Scores of the reference matching agree with the emitted shear. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.Appendix.Gen.Emit BSV2.Tensor BSV2.SparseCount
variable {p d : ℕ} {b : Family p d}
noncomputable section

theorem sectionStep_reference (z : WideJob p d b) (v : Request)
    (hv : v.ref < clockAt z) (hn : v.neg = false) :
    (sectionStep z (2*v.ref+1) (by rw [sectionProgram_length]; omega)).plan.w = scores z v := by
  unfold sectionStep
  rw [sectionPiece_odd z v.ref hv]
  unfold scores
  rw [hn]
  rfl

theorem sectionReference_balanced (z : WideJob p d b) (v : Request) :
    Balanced (scores z v) := by
  exact signed_balanced _ (Grid.Score.centered _) v.neg

theorem sectionReference_weights (z : WideJob p d b) (v : Request) :
    (pairPlan (Grid.Clock.pairs (Grid.Clock.Mirror.orient v.neg
      ((engine p d b).reference z v.ref)))).w = scores z v :=
  Grid.Clock.Mirror.signs_orient v.neg _

end
end BSV2.RAM.GridRun.Job.WideJob
