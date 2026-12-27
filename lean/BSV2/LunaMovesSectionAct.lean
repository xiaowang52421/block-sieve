import BSV2.LunaMovesSectionPlan

namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem lunaSectionShear_act (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).act =
      (Tensor.shearStep (Grid.Clock.pairs ((engine p d b).reference z r)) (ambient z)).act :=
  congrArg BSV2.Row.Step.act (lunaSectionShear_eq z r hr)

end
end BSV2.RAM.Main.Job.WideJob
