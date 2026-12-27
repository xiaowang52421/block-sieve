import BSV2.LunaSelectBad
import BSV2.RAMExitRequest

/-! The exceptional projection identities for the actual interval requests. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem project_bad_actions (z : WideJob p d b) (i : ℕ)
    (hi : i < (sectionProgram z).length) (loc₀ loc₁ loc₂ ref₀ ref₁ ref₂ : ℕ) :
    action z (projectRequest z loc₀ i (2*clockAt z) ref₀ true) =
        (tailMap z (i+1) * (sectionStep z i hi).act).transpose ∧
      action z (projectRequest z loc₁ i (i+1) ref₁ false) = (sectionStep z i hi).act ∧
      action z (projectRequest z loc₂ (i+1) (2*clockAt z) ref₂ true) =
        (tailMap z (i+1)).transpose := by
  refine ⟨?_, project_single z loc₁ i ref₁ hi, ?_⟩
  · calc
      action z (projectRequest z loc₀ i (2*clockAt z) ref₀ true) =
          (tailMap z i).transpose := project_tail z loc₀ i ref₀ true
      _ = _ := by rw [tailMap_step z i hi]
  · exact project_tail z loc₂ (i+1) ref₂ true

theorem project_badForward_clips (z : WideJob p d b) (i : ℕ)
    (hi : i < (sectionProgram z).length) (loc₀ loc₁ loc₂ ref₀ ref₁ ref₂ β : ℕ)
    (D : Plate z) :
    let P := (sectionStep z i hi).plan
    let A := (sectionStep z i hi).act
    let Q := tailMap z (i+1)
    let v₀ := projectRequest z loc₀ i (2*clockAt z) ref₀ true
    let v₁ := projectRequest z loc₁ i (i+1) ref₁ false
    let v₂ := projectRequest z loc₂ (i+1) (2*clockAt z) ref₂ true
    badForward z P A Q β D =
      clip z v₀ true (abnormal P β) D +
        clip z v₂ true (abnormal P β)
          (clip z v₁ false (abnormal P β) (maskPlate true (abnormal P β) D)) := by
  obtain ⟨h₀, h₁, h₂⟩ := project_bad_actions z i hi loc₀ loc₁ loc₂ ref₀ ref₁ ref₂
  exact badForward_clips z _ _ _ β D _ _ _ h₀ h₁ h₂

theorem project_badReverse_clips (z : WideJob p d b) (i : ℕ)
    (hi : i < (sectionProgram z).length) (loc₀ loc₁ loc₂ ref₀ ref₁ ref₂ β : ℕ)
    (D : Plate z) :
    let P := (sectionStep z i hi).plan
    let A := (sectionStep z i hi).act
    let Q := tailMap z (i+1)
    let v₀ := projectRequest z loc₀ i (2*clockAt z) ref₀ true
    let v₁ := projectRequest z loc₁ i (i+1) ref₁ false
    let v₂ := projectRequest z loc₂ (i+1) (2*clockAt z) ref₂ true
    badReverse z P A Q β D =
      maskPlate true (abnormal P β)
        (clip z v₁ true (abnormal P β) (clip z v₂ false (abnormal P β) D)) +
        clip z v₀ false (abnormal P β) D := by
  obtain ⟨h₀, h₁, h₂⟩ := project_bad_actions z i hi loc₀ loc₁ loc₂ ref₀ ref₁ ref₂
  exact badReverse_clips z _ _ _ β D _ _ _ h₀ h₁ h₂

end
end BSV2.RAM.Main.Job.WideJob
