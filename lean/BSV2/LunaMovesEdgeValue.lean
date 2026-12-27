import BSV2.RAMEdgeEntry
import BSV2.LunaSectionShearEntry

/-! The coefficient of an accepted edge of a forward shear. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount BSV2.Tensor
open scoped Classical
variable {p d b : ℕ} [Fact p.Prime]

noncomputable section

theorem lunaEdgeValue (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (Q : Pairs ((engine p d b).grid z))
    (hP : P = pairPlan Q) (hM : M = (shearStep Q (ambient z)).act)
    {β : ℕ} (a : Fin (points z)) (w : Fin (moveCount z β))
    (hc : visits z P β a w) (j k : Fin (rankAt z)) :
    edgeEntry z P M β a w j k = if j=k then 1 else 0 := by
  subst P
  subst M
  exact section_shear_choice_entry (ambient z) Q hc j k

end
end BSV2.RAM.Main.Job.WideJob
