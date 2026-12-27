import BSV2.LunaMovesSectionPlan

namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount BSV2.Tensor
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem lunaSectionShear_next (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z)
    {β : ℕ} (y : SparseCount.Address ((engine p d b).grid z)) (c : Code (axes z) β) :
    SparseCount.next (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).plan y c =
      SparseCount.next (pairPlan (Grid.Clock.pairs ((engine p d b).reference z r))) y c :=
  congrArg (fun L => SparseCount.next L y c) (lunaSectionShear_plan z r hr)

end
end BSV2.RAM.Main.Job.WideJob
