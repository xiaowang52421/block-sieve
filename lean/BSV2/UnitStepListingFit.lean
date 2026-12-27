import BSV2.UnitStepListing

/-! The count, the four words of every gate and all output references lie strictly inside the finite address space. The width multiplier depends only on the fixed gate constant. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

theorem listing_fit {C g l k : ℕ} {α : ℝ} (hl : 2 ≤ l) (ha : α ≤ 1)
    (hk : 4*C+3 ≤ K)
    (hc : (g:ℝ) ≤ (C:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α) :
    4*g+l^k < wordSize (l^k) K := by
  have hx := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (k:ℝ)+1 by simp) ha
  rw [Real.rpow_one] at hx
  have hb : g ≤ C*l^k*(k+1) := by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  let n := l^k
  have ht : k ≤ n := (depth_fit hl k 0).1
  have hg : g ≤ C*(n+2)^2 := by
    refine hb.trans ?_
    rw [mul_assoc,sq]
    exact Nat.mul_le_mul_left C (Nat.mul_le_mul (by dsimp [n]; omega) (by omega))
  have hu : 4*C+1 ≤ (n+2)^(4*C+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (4*C+1)*(n+2)^2 := by
      change 4*g+n ≤ _
      rw [Nat.add_mul,one_mul,mul_assoc]
      have hh : n ≤ (n+2)^2 := by nlinarith
      omega
    _ ≤ (n+2)^(4*C+1)*(n+2)^2 := Nat.mul_le_mul_right _ hu
    _ ≤ (n+2)^K := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hk
    _ < wordSize n K := word_fits n (by omega)

end BSV2.RAM.Machine.UnitStep
