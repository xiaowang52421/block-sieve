import BSV2.Growth

namespace BSV2.Grid
open Cost Filter Asymptotics
noncomputable section

def midBits (n : ℕ) := (H n+1)/2+8
def midSize (n : ℕ) := 2^midBits n

theorem midBits_pos (n : ℕ) : 0 < midBits n := by unfold midBits; omega

private theorem midBits_bounds (n : ℕ) :
    H n+16 ≤ 2*midBits n ∧ 2*midBits n ≤ H n+17 := by
  unfold midBits
  omega

theorem midSize_sq_lower (n : ℕ) : 65536*n.sqrt ≤ (midSize n)^2 := by
  have hs : n.sqrt < 2^(H n) := Boundary.power_height rfl
  calc
    _ ≤ 2^16 * 2^(H n) := Nat.mul_le_mul_left _ hs.le
    _ = 2^(H n+16) := by rw [pow_add]; ring
    _ ≤ 2^(2*midBits n) := Nat.pow_le_pow_right (by decide) (midBits_bounds n).1
    _ = _ := by unfold midSize; rw [← pow_mul]; congr 1; omega

theorem lt_midSize_pow (n : ℕ) : n < (midSize n)^4 := by
  have hs : n.sqrt < 2^(H n) := Boundary.power_height rfl
  have hn := Nat.lt_succ_sqrt n
  have hh : H n ≤ 2*midBits n := by have := (midBits_bounds n).1; omega
  calc
    _ < (2^(H n))^2 := by nlinarith
    _ ≤ (2^(2*midBits n))^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hh) _
    _ = _ := by unfold midSize; rw [← pow_mul,← pow_mul]; congr 1; omega

theorem midSize_le : ∀ᶠ n : ℕ in atTop, midSize n ≤ n := by
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 17),
    eventually_ge_atTop (4:ℕ)] with n hh hn
  have hb : midBits n ≤ H n := by unfold midBits; omega
  have h2 : 2^(H n) ≤ 2*n.sqrt := by
    have h := sqrt_lower (show 0<n by omega)
    have he : H n - 1 + 1 = H n := Nat.sub_add_cancel (H_pos n)
    rw [← he, pow_succ]
    omega
  exact ((Nat.pow_le_pow_right (by decide) hb).trans h2).trans
    (by have := Nat.sqrt_le n; have := Nat.sqrt_le_self n; nlinarith)

private theorem midSize_sq_upper (n : ℕ) (hn : 0<n) :
    (midSize n)^2 ≤ 2^18*n.sqrt := by
  have h : 2^(H n) ≤ 2*n.sqrt := by
    have hh := sqrt_lower hn
    have he : H n - 1 + 1 = H n := Nat.sub_add_cancel (H_pos n)
    rw [← he,pow_succ]
    omega
  calc
    _ = 2^(2*midBits n) := by unfold midSize; rw [← pow_mul]; congr 1; omega
    _ ≤ 2^(H n+17) := Nat.pow_le_pow_right (by decide) (midBits_bounds n).2
    _ ≤ _ := by rw [pow_add]; omega

theorem midSize_little :
    (fun n : ℕ => (midSize n:ℝ)+1) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)^20/c^2)
  filter_upwards [sqrt_to_top.eventually (eventually_ge_atTop k),
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hsq : (midSize n:ℝ)^2 ≤ (2:ℝ)^18*(n.sqrt:ℝ) := by
    exact_mod_cast midSize_sq_upper n (by omega)
  have hk' : (2:ℝ)^20 ≤ c^2*(n.sqrt:ℝ) := by
    have hkn : (k:ℝ) ≤ n.sqrt := by exact_mod_cast hn
    have h := (div_lt_iff₀ (by positivity : 0<c^2)).mp hk
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ n.sqrt by positivity)
  have hm : (1:ℝ) ≤ midSize n := by unfold midSize; exact_mod_cast (show 0 < (2:ℕ)^midBits n by positivity)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((midSize n:ℝ)-1),sq_nonneg (c*(n.sqrt:ℝ)-(midSize n:ℝ)-1)]

theorem height_little :
    (fun n : ℕ => (H n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) := by
  have hb : (fun n : ℕ => (H n:ℝ)) =O[atTop] (fun n => (midSize n:ℝ)+1) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    have hh : H n ≤ midSize n := by
      have h := Nat.lt_two_pow_self (n := (H n+1)/2)
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show (H n+1)/2+1 ≤ midBits n by unfold midBits; omega)
      rw [pow_succ] at hp
      unfold midSize
      omega
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact_mod_cast (hh.trans (Nat.le_add_right ..))
  exact hb.trans_isLittleO midSize_little

end
end BSV2.Grid
