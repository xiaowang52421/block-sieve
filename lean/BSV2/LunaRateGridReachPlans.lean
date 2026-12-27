import BSV2.LunaRateGridBranch
import BSV2.LunaSelectGridSection
import BSV2.Branch

/-! Plans for the actual grid section program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen SparseCount
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
local instance powerFact : Fact (1 < p^(d+1)) := ⟨Job.two p d⟩
noncomputable section

def ratePlans (z : WideJob p d b) :=
  Row.plans ((sectionProgram z).map (Tensor.emit (ambient z)))

omit [Fact p.Prime] in
theorem ratePlans_length (z : WideJob p d b) : (ratePlans z).length = 2*clockAt z := by
  simp only [ratePlans, Row.plans, List.length_map, sectionProgram_length]

omit [Fact p.Prime] in
theorem ratePlans_map_program (z : WideJob p d b) :
    ratePlans z = (sectionProgram z).map (fun x => (Tensor.emit (ambient z) x).plan) := by
  unfold ratePlans Row.plans
  exact List.map_map

omit [Fact p.Prime] in
theorem ratePlans_large (z : WideJob p d b) (he : 16000 ≤ ell z.val.n)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n) :
    Large (H z.val.n) (ell z.val.n) (ratePlans z).length 0 := by
  rw [ratePlans_length]
  refine ⟨hd, ?_⟩
  have he₂ : (4:ℕ) ≤ (ell z.val.n)^2 :=
    (by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (by omega : 2 ≤ ell z.val.n) 2)
  calc
    _ = 4*(ell z.val.n)^6 := by ring
    _ ≤ (ell z.val.n)^2 * (ell z.val.n)^6 := Nat.mul_le_mul_right _ he₂
    _ = (ell z.val.n)^8 := by rw [← pow_add]
    _ ≤ H z.val.n := Boundary.ell_power_le_height rfl (by omega)

omit [Fact p.Prime] in
theorem packs_succ_le_rows (z : WideJob p d b) :
    z.val.packs+1 ≤ 2*z.val.P.r := by
  have hp : z.val.packs ≤ z.val.P.r := Row.chunk_le_self _ (Boundary.lanes_pos ..)
  have hr := z.val.many
  omega

end
end BSV2.RAM.GridRun.Job.WideJob


