import BSV2.LunaSectionShearCompiler
import BSV2.AppendixBankInvoke

/-! Every prime-power component has a uniform executable shear source
for any exponent strictly greater than one half. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open Cost
variable {p b : ℕ} {α : ℝ}

theorem shear_primePower (hp : p.Prime) (ν : ℕ) (hα : (1:ℝ)/2 < α) :
    let : NeZero (p^(ν+1)) := ⟨(pow_pos hp.pos _).ne'⟩
    Nonempty (UniformShear (p^(ν+1)) α) := by
  classical
  let : NeZero (p^(ν+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨j,hj,hj'⟩ := choose_stage (half_pos (sub_pos.mpr hα))
  have ha : stageRate j ≤ α := by
    unfold stageRate
    linarith
  obtain ⟨A⟩ := engine_exists hp ν
  obtain ⟨C⟩ := compiler_exists A
  exact ⟨ofCompiler A C hj ha⟩

theorem shear_part (q : Part b) (hα : (1:ℝ)/2 < α) :
    letI : NeZero (Part.modulus q) := part_ne q
    Nonempty (UniformShear (Part.modulus q) α) := by
  exact shear_primePower (Part.prime q) (Part.exponent q) hα

end BSV2.Appendix.Gen.Emit.Bank