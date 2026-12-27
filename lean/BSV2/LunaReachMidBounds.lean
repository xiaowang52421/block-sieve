import BSV2.LunaSectionMidBounds
import BSV2.LunaSpaceMidHeaderBase

namespace BSV2.RAM.Lookup
open Grid
variable {N S x n : ℕ}

theorem mid_den_pos (hN : 4 ≤ N) : 0 < midpointSum N (2*N) := by
  have h3 := Nat.pow_le_pow_right (show 0 < N by omega) (by decide : 2 ≤ 3)
  have ht : 0 < 2*N^3/(2*N+1) := Nat.div_pos (by nlinarith) (by omega)
  have hm : midpointSum N (N+1) ≤ midpointSum N (2*N) := by
    unfold midpointSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico_right (by omega)
    · intros
      exact Nat.zero_le _
  rw [midpointSum_succ (le_refl N),midpointSum_zero,zero_add] at hm
  exact ht.trans_le hm

theorem mid_value_le (hN : 4 ≤ N) (hS : S ≤ N^2) (hx : 0 < x) (hxN : x < N^4) :
    midpointRaw midpointSum N S x ≤ (N+2)^20 := by
  have ha : 0+N+1 ≤ (N+2)^20 :=
    (show 0+N+1 ≤ N+2 by omega).trans (Nat.le_self_pow (by decide : 20 ≠ 0) _)
  exact (mid_bounds hN hS hx hxN ha le_rfl (mid_den_pos hN)).result

private theorem twice_le_pow (j : ℕ) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      have hp : 0 < 2^(j+1) := by positivity
      omega

theorem midSize_four (n : ℕ) : 4 ≤ midSize n := by
  change 2^2 ≤ 2^midBits n
  exact Nat.pow_le_pow_right (by decide) (by unfold midBits; omega)

theorem mid_height_le (n : ℕ) : H n ≤ midSize n := by
  have hh : H n ≤ 2*midBits n := by unfold midBits; omega
  exact hh.trans (twice_le_pow _)

theorem mid_scale {n S : ℕ} (hS : S ≤ n.sqrt) : S ≤ (midSize n)^2 := by
  have h := midSize_sq_lower n
  omega

end BSV2.RAM.Lookup
