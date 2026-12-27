import BSV2.LunaSelectClip
import BSV2.LunaEdgesBad

/-! Express both exceptional contributions using request projections. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem badForward_clips (z : WideJob p d b) (P : AxisPlan z) (A Q : MapAt z)
    (β : ℕ) (D : Plate z) (v₀ v₁ v₂ : Request)
    (h₀ : action z v₀ = (Q*A).transpose) (h₁ : action z v₁ = A)
    (h₂ : action z v₂ = Q.transpose) :
    badForward z P A Q β D =
      clip z v₀ true (abnormal P β) D +
        clip z v₂ true (abnormal P β)
          (clip z v₁ false (abnormal P β) (maskPlate true (abnormal P β) D)) := by
  simp only [badForward, clip_reverse, clip_forward, h₀, h₁, h₂,
    Matrix.transpose_transpose, maskPlate_idem]

theorem badReverse_clips (z : WideJob p d b) (P : AxisPlan z) (A Q : MapAt z)
    (β : ℕ) (D : Plate z) (v₀ v₁ v₂ : Request)
    (h₀ : action z v₀ = (Q*A).transpose) (h₁ : action z v₁ = A)
    (h₂ : action z v₂ = Q.transpose) :
    badReverse z P A Q β D =
      maskPlate true (abnormal P β)
        (clip z v₁ true (abnormal P β) (clip z v₂ false (abnormal P β) D)) +
        clip z v₀ false (abnormal P β) D := by
  simp only [badReverse, clip_reverse, clip_forward, h₀, h₁, h₂, maskPlate_idem]
  exact add_comm (G := Plate z) _ _

end
end BSV2.RAM.Main.Job.WideJob
