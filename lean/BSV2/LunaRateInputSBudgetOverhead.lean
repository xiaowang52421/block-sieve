import BSV2.LunaRateInputSBudget
import BSV2.LunaRateInputSPrep
import BSV2.RecoverRates

namespace BSV2.RAM.AtResolution

open Cost Filter

/-- Complete preprocessing and output, at any supplied legal resolution. -/
theorem overhead_budget (α : ℝ) :
    Budget α 9 (fun n S => Recovery.elapsed n S + Recovery.outputTime n + 4) := by
  refine ⟨9*(Recovery.coefficient+113),?_⟩
  exact Eventually.of_forall fun n S hs => by
    have hp : 0 < S := by have := hs.1; omega
    have hm : 0 < n.sqrt := by have := hs.1; have := hs.2.1; omega
    have hw : n.sqrt ≤ width n S := width_ge hp hs.2.1
    have ho : Recovery.outputTime n+4 ≤ 113*n.sqrt := by
      have hh := slots_le n
      unfold Recovery.outputTime
      omega
    have ho' : Recovery.outputTime n+4 ≤ 113*width n S*ell n^9 := by
      exact (ho.trans (Nat.mul_le_mul_left _ hw)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (ell_pos n)))
    have ht : Recovery.elapsed n S + Recovery.outputTime n + 4 ≤
        (Recovery.coefficient+113)*width n S*ell n^9 := by
      calc
        _ ≤ (Recovery.elapsed n S+1)+(Recovery.outputTime n+4) := by omega
        _ ≤ Recovery.coefficient*width n S*ell n^9+113*width n S*ell n^9 :=
          Nat.add_le_add (Recovery.bound hs) ho'
        _ = _ := by ring
    have hr : ((Recovery.elapsed n S + Recovery.outputTime n + 4 : ℕ) : ℝ) ≤
        ((Recovery.coefficient+113 : ℕ) : ℝ) * (width n S : ℝ) * (ell n : ℝ)^9 := by
      exact_mod_cast ht
    calc
      _ ≤ ((Recovery.coefficient+113 : ℕ) : ℝ) * (width n S : ℝ) * (ell n : ℝ)^9 := hr
      _ ≤ ((Recovery.coefficient+113 : ℕ) : ℝ) * (9*inputAmount n S α) *
          (ell n : ℝ)^9 := by
        gcongr
        exact width_input_le hs
      _ = _ := by push_cast; ring

end BSV2.RAM.AtResolution
