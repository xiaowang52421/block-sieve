import BSV2.AppendixBase
import BSV2.LiftRoot

/-! A primitive residue root and a prime-to-residue-characteristic radix give a phase. -/
namespace BSV2.Appendix.LocalData
variable {K : Type} [CommRing K] {p ν l : ℕ} [Fact p.Prime]
variable (D : BSV2.Appendix.LocalData K p ν)
include D

theorem radix_unit (hl : l.Prime) (hpl : p ≠ l) : IsUnit (l : K) := by
  apply Lifting.survives D.reduce D.kernel D.nilpotent (Fact.out : p.Prime).pos
  rw [map_natCast]
  intro h
  have hd : p ∣ l := (CharP.cast_eq_zero_iff D.residue p l).mp h
  rcases (Nat.dvd_prime hl).mp hd with he | he
  · exact (Fact.out : p.Prime).ne_one he
  · exact hpl he

noncomputable def phase (ζ : K) (hl : l.Prime) (hpl : p ≠ l)
    (hz : ζ ^ l = 1) (hord : orderOf (D.reduce ζ) = l) : Phase K l := by
  classical
  have hu : IsUnit (l : K) := D.radix_unit hl hpl
  have hr : IsPrimitiveRoot (D.reduce ζ) l := IsPrimitiveRoot.iff_orderOf.mpr hord
  exact {
    pos := hl.pos
    root := ζ
    inv := ↑(hu.unit⁻¹)
    periodic := hz
    sep := by
      intro j hj hjl
      apply Lifting.survives D.reduce D.kernel D.nilpotent (Fact.out : p.Prime).pos
      rw [map_sub, map_pow, map_one, sub_ne_zero]
      exact hr.pow_ne_one_of_pos_of_lt hj.ne' hjl
    scale := by
      calc
        ↑(hu.unit⁻¹) * (l : K) = ↑(hu.unit⁻¹) * ↑hu.unit := by rw [hu.unit_spec]
        _ = 1 := hu.unit.inv_val
  }

@[simp] theorem phase_root (ζ : K) (hl : l.Prime) (hpl : p ≠ l)
    (hz : ζ ^ l = 1) (hord : orderOf (D.reduce ζ) = l) :
    (D.phase ζ hl hpl hz hord).root = ζ := rfl

end BSV2.Appendix.LocalData