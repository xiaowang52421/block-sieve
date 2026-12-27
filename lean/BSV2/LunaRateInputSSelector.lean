import BSV2.RAMPreamble

namespace BSV2.Cost

/-- Legal resolutions need not be representable by the existing balanced
selector, even allowing an arbitrary denominator function. -/
theorem resolution_not_surjective :
    Resolution 65536 33 ∧ ∀ a : ℕ → ℕ, RAM.resolution a 65536 ≠ 33 := by
  have hm : Nat.sqrt 65536 = 256 := Nat.sqrt_eq 256
  have hh : H 65536 = 9 := by unfold H; rw [hm]; decide

  constructor
  · unfold Resolution
    rw [hh, hm]
    decide
  intro a
  have hs : shift 65536 1 (a 65536) ≤ 3 := by
    unfold shift
    rw [hh, Nat.mul_one]
    exact Nat.div_le_self _ _
  unfold RAM.resolution balanced groupSize
  rw [hm]
  generalize shift 65536 1 (a 65536) = q at *
  interval_cases q <;> decide

end BSV2.Cost

