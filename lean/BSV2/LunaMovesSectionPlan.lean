import BSV2.LunaSectionSteps
import BSV2.LunaSectionShearEntry

/-! The concrete odd step is the forward shear of the reference tick. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem lunaSectionShear_eq (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega) =
      Tensor.shearStep (Grid.Clock.pairs ((engine p d b).reference z r)) (ambient z) := by
  unfold sectionStep
  rw [sectionPiece_odd z r hr]
  rfl

theorem lunaSectionShear_plan (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).plan =
      Tensor.pairPlan (Grid.Clock.pairs ((engine p d b).reference z r)) := by
  rw [lunaSectionShear_eq z r hr]
  rfl

end
end BSV2.RAM.Main.Job.WideJob
