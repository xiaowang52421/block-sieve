import BSV2.RAMMainExit

/-! Each prime-power answer contributes a fixed multiple to the
accumulator. All constants here depend on the fixed modulus only. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

namespace CRT
open BSV2.Part Finset

theorem part_pos (i : Part b) : 0 < i.modulus := Nat.pow_pos i.prime.pos

def complement (i : Part b) := b/i.modulus

def selector (i : Part b) : ZMod b :=
  (complement i : ZMod b) * (((complement i : ZMod i.modulus)⁻¹).val : ZMod b)

def inject (i : Part b) (u : ZMod i.modulus) : ZMod b := selector i * u.val

theorem project_val [NeZero b] (i : Part b) (u : ZMod b) : i.project u = u.val := by
  rw [← map_natCast i.project,ZMod.natCast_zmod_val]

theorem project_selector [NeZero b] (i : Part b) : i.project (selector i) = 1 := by
  let : NeZero i.modulus := ⟨(part_pos i).ne'⟩
  have e : Nat.Coprime (complement i) i.modulus := by
    unfold complement
    rw [modulus_eq]
    exact (Nat.coprime_ordCompl i.prime (NeZero.ne b)).symm.pow_right _
  rw [selector,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr e)

theorem other {i j : Part b} (h : i≠j) : j.project (selector i) = 0 := by
  have e : j.modulus ∣ complement i := by
    unfold complement
    rw [i.modulus_eq]
    apply Nat.dvd_ordCompl_of_dvd_not_dvd j.modulus_dvd
    intro ht
    exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq i.prime j.prime).mp
      (i.prime.dvd_of_dvd_pow ht)))
  rw [selector,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff ..).mpr e,zero_mul]

theorem recover [NeZero b] (u : ZMod b) :
    ∑ i : Part b, inject i (i.project u) = u := by
  apply joint
  intro j
  let : NeZero j.modulus := ⟨(part_pos j).ne'⟩
  rw [map_sum,Finset.sum_eq_single j]
  · rw [inject,map_mul,project_selector,one_mul,map_natCast,ZMod.natCast_zmod_val]
  · intro i _ hij
    rw [inject,map_mul,other hij,zero_mul]
  · simp

end CRT

end BSV2.RAM.Main
