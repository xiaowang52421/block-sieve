import BSV2.Harmonic

/-! Integer midpoint sums for the logarithm table. -/
namespace BSV2.Grid
open Finset
variable {N j : ℕ}

def midpointSum (N j : ℕ) : ℕ := ∑ i ∈ Ico N j, 2*N^3/(2*i+1)

theorem midpointSum_succ (h : N ≤ j) :
    midpointSum N (j+1) = midpointSum N j + 2*N^3/(2*j+1) := by
  unfold midpointSum
  exact sum_Ico_succ_top h _

theorem midpointSum_zero (N : ℕ) : midpointSum N N = 0 := by
  simp [midpointSum]

end BSV2.Grid
