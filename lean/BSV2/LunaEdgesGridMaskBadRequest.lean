import BSV2.LunaEdgesGridBadRequest
import BSV2.LunaSelectGridSteps
import BSV2.LunaReachGridLayout

/-! The odd-step exceptional projections are three physical interval requests. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}

private theorem sectionStep_plan_congr (z : WideJob p d b) {i i' : ℕ}
    (hi : i < (sectionProgram z).length) (hi' : i' < (sectionProgram z).length)
    (h : i = i') : (sectionStep z i hi).plan = (sectionStep z i' hi').plan := by
  subst i'
  rfl

theorem odd_section_plan (z : WideJob p d b) (i : ℕ)
    (hi : i < (sectionProgram z).length) (ho : i % 2 = 1)
    (hr : i/2 < clockAt z) :
    (sectionStep z i hi).plan =
      (sectionStep z (2*(i/2)+1) (by rw [sectionProgram_length]; omega)).plan := by
  have he : i = 2*(i/2)+1 := by omega
  exact sectionStep_plan_congr z hi (by rw [sectionProgram_length]; omega) he

theorem project_badAt_forward (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (ho : i % 2 = 1)
    (hr : i/2 < clockAt z) (D : Plate z) :
    let T := abnormal (sectionStep z (2*(i/2)+1)
      (by rw [sectionProgram_length]; omega)).plan (betaJ z j)
    let v₀ := projectRequest z (tempAt z) i (2*clockAt z) (i/2) true
    let v₁ := projectRequest z (tempAt z) i (i+1) (i/2) false
    let v₂ := projectRequest z (tempAt z) (i+1) (2*clockAt z) (i/2) true
    badAt z false j i hi D =
      clip z v₀ true T D + clip z v₂ true T (clip z v₁ false T (maskPlate true T D)) := by
  have h := project_badForward_clips z i hi (tempAt z) (tempAt z) (tempAt z)
    (i/2) (i/2) (i/2) (betaJ z j) D
  dsimp only at h ⊢
  rw [badAt]
  simp only [Bool.false_eq_true,↓reduceIte,← odd_section_plan z i hi ho hr]
  exact h

theorem project_badAt_reverse (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (ho : i % 2 = 1)
    (hr : i/2 < clockAt z) (D : Plate z) :
    let T := abnormal (sectionStep z (2*(i/2)+1)
      (by rw [sectionProgram_length]; omega)).plan (betaJ z j)
    let v₀ := projectRequest z (tempAt z) i (2*clockAt z) (i/2) true
    let v₁ := projectRequest z (tempAt z) i (i+1) (i/2) false
    let v₂ := projectRequest z (tempAt z) (i+1) (2*clockAt z) (i/2) true
    badAt z true j i hi D =
      maskPlate true T (clip z v₁ true T (clip z v₂ false T D)) + clip z v₀ false T D := by
  have h := project_badReverse_clips z i hi (tempAt z) (tempAt z) (tempAt z)
    (i/2) (i/2) (i/2) (betaJ z j) D
  dsimp only at h ⊢
  rw [badAt]
  simp only [↓reduceIte,← odd_section_plan z i hi ho hr]
  exact h

end
end BSV2.RAM.GridRun.Job.WideJob

