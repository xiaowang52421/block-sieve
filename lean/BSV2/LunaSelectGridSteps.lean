import BSV2.LunaSelectGridSection

/-! The even and odd emitted steps are the visible tick's monomial and shear. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM.Gen BSV2.Sync BSV2.Tensor BSV2.Appendix.Gen.Emit
variable {p d : ℕ} {b : Family p d}
noncomputable section

theorem sectionStep_even_eq (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    sectionStep z (2*r) (by rw [sectionProgram_length]; omega) =
      Mono.step (fun i => (((engine p d b).ticks z i r)).asMono) (ambient z) := by
  unfold sectionStep
  rw [sectionPiece_even z r hr]
  rfl

theorem sectionStep_even_plan (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r) (by rw [sectionProgram_length]; omega)).plan =
      Mono.plan (fun i => (((engine p d b).ticks z i r)).asMono) := by
  rw [sectionStep_even_eq z r hr]
  rfl

theorem sectionStep_even_act (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r) (by rw [sectionProgram_length]; omega)).act =
      (ambient z).expandMatrix (Tensor.product
        (Mono.axes (fun i => (((engine p d b).ticks z i r)).asMono))) := by
  rw [sectionStep_even_eq z r hr]
  rfl

theorem sectionStep_odd_eq (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega) =
      shearStep (Grid.Clock.pairs ((engine p d b).reference z r)) (ambient z) := by
  unfold sectionStep
  rw [sectionPiece_odd z r hr]
  rfl

theorem sectionStep_odd_plan (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).plan =
      pairPlan (Grid.Clock.pairs ((engine p d b).reference z r)) := by
  rw [sectionStep_odd_eq z r hr]
  rfl

theorem sectionStep_odd_act (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :
    (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).act =
      (shearStep (Grid.Clock.pairs ((engine p d b).reference z r)) (ambient z)).act :=
  congrArg Row.Step.act (sectionStep_odd_eq z r hr)

end
end BSV2.RAM.GridRun.Job.WideJob
