import BSV2.LunaSectionSteps
import BSV2.LunaSpaceStart
import BSV2.LunaRateBranch

/-! Plans and control bounds of the complete emitted clock program. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount
variable {p d b : ℕ} [Fact p.Prime]
local instance powerFact : Fact (1 < p^(d+1)) := ⟨Job.two p d⟩
noncomputable section

def ratePlans (z : WideJob p d b) :=
  Row.plans ((sectionProgram z).map (Tensor.emit (ambient z)))

theorem ratePlans_length (z : WideJob p d b) : (ratePlans z).length = 2*clockAt z := by
  simp only [ratePlans, Row.plans, List.length_map, sectionProgram_length]

theorem ratePlans_large (z : WideJob p d b) (he : 16000 ≤ ell z.val.n) :
    Large (H z.val.n) (ell z.val.n) (ratePlans z).length 0 := by
  rw [ratePlans_length]
  refine ⟨divisor_clock_sq_le_height z he, ?_⟩
  have he₂ : (4:ℕ) ≤ (ell z.val.n)^2 :=
    (by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (by omega : 2 ≤ ell z.val.n) 2)
  calc
    _ = 4*(ell z.val.n)^6 := by ring
    _ ≤ (ell z.val.n)^2 * (ell z.val.n)^6 := Nat.mul_le_mul_right _ he₂
    _ = (ell z.val.n)^8 := by rw [← pow_add]
    _ ≤ H z.val.n := Boundary.ell_power_le_height rfl (by omega)

theorem packs_succ_le_rows (z : WideJob p d b) :
    z.val.packs+1 ≤ 2*z.val.P.r := by
  have hp : z.val.packs ≤ z.val.P.r :=
    Row.chunk_le_self _ (Boundary.lanes_pos ..)
  have hr : 0 < z.val.P.r :=
    (show 0 < Supply.padding z.val.n by unfold Supply.padding; positivity).trans_le
      z.val.design.manyRows
  omega

end
end BSV2.RAM.Main.Job.WideJob


