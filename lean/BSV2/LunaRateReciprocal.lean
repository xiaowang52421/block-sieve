import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

namespace BSV2.RAM.Main

theorem reciprocal_exists {δ : ℝ} (hl : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ d : ℕ, 4 ≤ d ∧ 1/(d:ℝ) ≤ δ ∧ δ ≤ 2*(1/(d:ℝ)) := by
  let d := ⌊2/δ⌋₊
  have hd : 4 ≤ d := Nat.le_floor (by
    change (4:ℝ) ≤ 2/δ
    apply (le_div_iff₀ hl).2
    linarith)
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₁ : (d:ℝ) ≤ 2/δ := Nat.floor_le (by positivity)
  have h₂ : 2/δ < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁' := (le_div_iff₀ hl).mp h₁
  have h₂' := (div_lt_iff₀ hl).mp h₂
  refine ⟨d,hd,?_,?_⟩
  · apply (div_le_iff₀ hd').2
    linarith
  · rw [mul_one_div]
    apply (le_div_iff₀ hd').2
    linarith

end BSV2.RAM.Main

