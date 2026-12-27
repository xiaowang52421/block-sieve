import BSV2.LunaEdgesAt
import BSV2.LunaSectionMono

/-! The diagonal steps contribute no abnormal term. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem badAt_even (z : WideJob p d b) (rev : Bool) (j r : ℕ)
    (hr : r < clockAt z) (hi : 2*r < (sectionProgram z).length) (D : Plate z) :
    badAt z rev j (2*r) hi D = 0 := by
  have hs : (sectionStep z (2*r) hi).plan.shear = false := by
    rw [sectionStep_mono_plan z r hr]
    rfl
  cases rev
  · exact (bad_mono z hs _ _ _ _).1
  · exact (bad_mono z hs _ _ _ _).2

theorem badAt_even_mod (z : WideJob p d b) (rev : Bool) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (ho : i % 2 = 0) (D : Plate z) :
    badAt z rev j i hi D = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, i = 2*r := ⟨i / 2, by omega⟩
  subst i
  have hr : r < clockAt z := by
    have hlen := sectionProgram_length z
    omega
  exact badAt_even z rev j r hr hi D

end
end BSV2.RAM.Main.Job.WideJob
