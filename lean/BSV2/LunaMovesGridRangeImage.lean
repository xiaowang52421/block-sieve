import BSV2.LunaMovesGridRangeEncoding
import BSV2.GridRunImage

/-! The canonical image fits in the same word size. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Boundary BSV2.RAM
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

theorem image_lt_height (z : WideJob p d b) (D : Plate z) (a : ℕ) :
    imageOf z D a < 2 ^ (p^(d+1) * H z.val.n) := by
  have hq : 2 ≤ p^(d+1) := Job.two p d
  have hp : 0 < p^(d+1) * H z.val.n :=
    Nat.mul_pos (by omega) (by unfold H; omega)
  have h1 : 1 < (2:ℕ) ^ (p^(d+1) * H z.val.n) := Nat.one_lt_pow hp.ne' (by decide)
  by_cases ha : a < points z
  · by_cases hb : (⟨a,ha⟩ : Fin (points z)) ∈ z.val.support false 0
    · rw [imageOf,dite_eq_left ha,ite_eq_left hb]
      exact h1
    · rw [imageOf,dite_eq_left ha,ite_eq_right hb]
      exact (by decide : 0 < 1) |>.trans h1
  by_cases hb : slotAt z 0 ≤ a ∧ a - slotAt z 0 < extent z
  · rw [imageOf,dite_eq_right ha,dite_eq_left hb]
    exact packed_lt_height _ _ hq _
  · rw [imageOf,dite_eq_right ha,dite_eq_right hb]
    exact (by decide : 0 < 1) |>.trans h1

theorem image_lt_word (z : WideJob p d b) (D : Plate z) (a : ℕ) :
    imageOf z D a < 2 ^ RAM.wordBits z.val.n (p^(d+1)) :=
  (image_lt_height z D a).trans_le
    (Nat.pow_le_pow_right (by decide) (height_wordBits _ _))


theorem image_lt_word_of_le (z : WideJob p d b) (D : Plate z) (a c : ℕ)
    (hc : p^(d+1) ≤ c) : imageOf z D a < 2 ^ RAM.wordBits z.val.n c :=
  (image_lt_height z D a).trans_le
    (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right (H z.val.n) hc).trans (height_wordBits z.val.n c)))
end
end BSV2.RAM.GridRun.Job.WideJob


