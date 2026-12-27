import BSV2.ShearConvert
import BSV2.LunaReachListCommand
import BSV2.LunaSectionShearPrime

/-! The two calling conventions preserve the same circuits, including width zero. Above one half, the in-project construction supplies the ordinary hypothesis. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor RAM.Tape RAM.Planes
variable {b : ℕ} [NeZero b] {α : ℝ}

theorem UniformShear.listed (U : UniformShear b α) :
    ∃ V : GeneratedShear b α, V.table=U.table ∧ V.factor=U.factor := by
  obtain ⟨a,q,h⟩ := U.listCommand_ok
  refine ⟨⟨U.factor,a,q,U.table,U.good,U.count,?_⟩,rfl,rfl⟩
  intro k
  obtain ⟨w,hw,hc,hp⟩ := h k
  exact ⟨w,hw,listing_of_prefix (span U.factor k) hc hp⟩

theorem listed_iff_uniform (b : ℕ) [NeZero b] (hu : α ≤ 1) :
    Nonempty (GeneratedShear b α) ↔ Nonempty (UniformShear b α) := by
  constructor
  · rintro ⟨U⟩
    exact U.source hu
  · rintro ⟨U⟩
    obtain ⟨V,_⟩ := U.listed
    exact ⟨V⟩

theorem prime_power_listing {p : ℕ} (hp : p.Prime) (d : ℕ) (hl : 1/2 < α) :
    letI : NeZero (p^(d+1)) := ⟨(pow_pos hp.pos _).ne'⟩
    Nonempty (GeneratedShear (p^(d+1)) α) := by
  let : NeZero (p^(d+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨U⟩ := shear_primePower hp d hl
  obtain ⟨V,_⟩ := U.listed
  exact ⟨V⟩

end BSV2.Appendix.Gen.Emit.Bank
