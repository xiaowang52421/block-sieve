import BSV2.LunaSelectMidTagRun
import BSV2.LunaSpaceMidHeaderRate
import BSV2.LunaEdgesLabelsConcrete

/-! Storage, address and integer bounds for the sublinear preprocessing in the label lemma. The table base can be chosen anywhere through n+2. -/
namespace BSV2.RAM.Lookup
open Grid Cost Filter Asymptotics
variable {n d B : ℕ}

def labelSpace (n : ℕ) := 3+((midSize n+1)+(midSize n+1))

theorem labelSpace_little : (fun n => (labelSpace n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) := by
  have h : (fun n => (labelSpace n:ℝ)) =O[atTop] (fun n => (midHeaderTime n:ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact_mod_cast (show labelSpace n ≤ midHeaderTime n by unfold labelSpace midHeaderTime; omega)
  exact h.trans_isLittleO midHeaderTime_little

theorem labelSize_bound (hn : 32 ≤ n.sqrt) : midSize n + 2 ≤ (n+2)^2 := by
  have h := Nat.sqrt_le_self n
  have hp : 0 < n := by omega
  have h₁ : midBits n ≤ H n + 8 := by unfold midBits; omega
  have h₂ : 2^(H n) ≤ 2*n.sqrt := by
    have hl := sqrt_lower hp
    have he : H n-1+1 = H n := Nat.sub_add_cancel (H_pos n)
    rw [← he,pow_succ]
    omega
  have h₃ : midSize n ≤ 2^(H n)*256 := by
    rw [show (256:ℕ) = 2^8 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h₁
  have hg : 512 ≤ n := by nlinarith [Nat.sqrt_le n]
  nlinarith

theorem label_room (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (hw : (n+2)^60 ≤ B) :
    2*(n+2) ≤ B ∧ d+3+(midSize n+1)+(midSize n+1) ≤ B ∧ (midSize n+2)^30 ≤ B := by
  have hm := labelSize_bound hn
  have h₃ : (n+2)^3 ≤ B := (Nat.pow_le_pow_right (by omega) (by decide)).trans hw
  have h := Nat.sqrt_le_self n
  refine ⟨(scale_small h₃).2.1,?_,?_⟩
  · have hl : 4*(n+2)^2 ≤ B := by
      rw [pow_succ] at h₃
      exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ n+2)).trans (by rwa [mul_comm])
    nlinarith
  · exact (Nat.pow_le_pow_left hm 30).trans (by rw [← pow_mul]; exact hw)

end BSV2.RAM.Lookup
