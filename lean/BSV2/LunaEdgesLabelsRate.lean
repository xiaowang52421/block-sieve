import BSV2.LunaEdgesLabelsSpec
import BSV2.LunaRateMid

namespace BSV2.Grid

theorem midSize_four (n : ℕ) : 4 ≤ midSize n := by
  unfold midSize
  have h : 2 ≤ midBits n := by unfold midBits; omega
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem midSize_enough {n S : ℕ} (h : S ≤ n.sqrt) :
    512*S ≤ (midSize n)^2 := by
  calc
    512*S ≤ 65536*n.sqrt := by omega
    _ ≤ _ := midSize_sq_lower n

def midpointLabelsAt (C : ℕ → ℕ → ℕ) (n S : ℕ) (hs : 32 ≤ S)
    (hu : S ≤ n.sqrt)
    (hC : ∀ j, midSize n ≤ j → j ≤ 2*midSize n →
      ((midSize n:ℕ):ℝ)^3 * Real.log ((j:ℝ)/midSize n) - 2*(midSize n) ≤
        (C (midSize n) j:ℝ) ∧
      (C (midSize n) j:ℝ) ≤
        ((midSize n:ℕ):ℝ)^3 * Real.log ((j:ℝ)/midSize n) + 2*(midSize n)) :
    Labels n S :=
  midpointLabels C n S (midSize n) hs hu (midSize_four n) (midSize_enough hu) hC

end BSV2.Grid
