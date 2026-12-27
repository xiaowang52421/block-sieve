import BSV2.LunaSectionSteps

/-! The even emitted step is the actual monomial layer of the clock. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.Tensor
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

theorem sectionStep_mono_plan (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r) (by rw [sectionProgram_length]; omega)).plan =
      Mono.plan (fun i => (((engine p d b).ticks z i r)).asMono) := by
  unfold sectionStep
  rw [sectionPiece_even z r hr]
  rfl

theorem sectionStep_mono_act (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r) (by rw [sectionProgram_length]; omega)).act =
      (ambient z).expandMatrix
        (Tensor.product (Mono.axes (fun i => (((engine p d b).ticks z i r)).asMono))) := by
  unfold sectionStep
  rw [sectionPiece_even z r hr]
  rfl

def sectionMonoDestination (z : WideJob p d b) (r : ℕ) (_hr : r < clockAt z)
    (y : SparseCount.Address ((engine p d b).grid z)) :=
  (sectionStep z (2*r) (by rw [sectionProgram_length]; omega)).plan.mono y

end
end BSV2.RAM.Main.Job.WideJob







