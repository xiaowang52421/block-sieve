import BSV2.LunaRateScanSum

/-! Relate the plan list used in the fee bounds to the emitted program. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
local instance actualPowerFact : Fact (1 < p^(d+1)) := ⟨Job.two p d⟩
noncomputable section

theorem ratePlans_length_program (z : WideJob p d b) :
    (ratePlans z).length = (sectionProgram z).length := by
  simp only [ratePlans, Row.plans, List.length_map]

theorem ratePlans_map_program (z : WideJob p d b) :
    ratePlans z = (sectionProgram z).map (fun x => (Tensor.emit (ambient z) x).plan) := by
  unfold ratePlans Row.plans
  exact List.map_map

end
end BSV2.RAM.Main.Job.WideJob
