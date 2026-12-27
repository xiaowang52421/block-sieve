import BSV2.LunaMovesSectionChoices

namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount BSV2.Tensor
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem lunaSectionMove_ref_entry (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z)
    {β : ℕ} {y : SparseCount.Address ((engine p d b).grid z)}
    {k : Fin ((axes z+1)^β)}
    (hc : codeDecode k ∈ choices
      (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).plan β y)
    (j l : Fin (rankAt z)) :
    (shearStep (Grid.Clock.pairs ((engine p d b).reference z r)) (ambient z)).act
      (SparseCount.next (pairPlan (Grid.Clock.pairs ((engine p d b).reference z r)))
        y (codeDecode k), j) (y,l) = if j=l then 1 else 0 := by
  rw [lunaSectionShear_plan z r hr] at hc
  exact section_shear_choice_entry (ambient z) _ hc j l

end
end BSV2.RAM.Main.Job.WideJob
