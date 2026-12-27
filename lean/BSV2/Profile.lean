import BSV2.CRT

/-! Uniform summation of the sparse profile. The constant is independent of α. -/
namespace BSV2.Cost
open Finset Real
variable {n N m h r e S j k : ℕ} {α : ℝ}

theorem H_pos (n : ℕ) : 0 < H n := Nat.succ_pos _
theorem ell_pos (n : ℕ) : 0 < ell n := Nat.succ_pos _
theorem height_lt (n : ℕ) : H n < 2^ell n := Boundary.log_height rfl

noncomputable def profile (h : ℕ) (α : ℝ) (u : ℕ) :=
  min ((h:ℝ)^α) (((h:ℝ)/(1+u))^(2*α))

/-- A single harmonic majorant handles the dense and sparse regimes, including α=1/2. -/
theorem profile_le (hh : 0 < h) (ha : (1:ℝ)/2 ≤ α) (u : ℕ) :
    profile h α u ≤ (h:ℝ)^(α+1/2) * (1 / (1+(u:ℝ))) := by
  have hp : (0:ℝ) < h := by positivity
  let a : ℝ := (h:ℝ) ^ ((1:ℝ)/2)
  let b : ℝ := 1+u
  have hb : 0 < b := by unfold b; positivity
  have hA : 0 < a := Real.rpow_pos_of_pos hp _
  have hsq : a*a = (h:ℝ) := by
    rw [← sq, show a = √(h:ℝ) from (Real.sqrt_eq_rpow _).symm, Real.sq_sqrt hp.le]
  have hr : (h:ℝ)^(α+1/2) * (1 / (1+(u:ℝ))) = (h:ℝ)^α * (a/b) := by
    rw [Real.rpow_add hp]
    unfold a b
    ring
  rw [hr]
  rcases le_total b a with hba|hab
  · exact min_le_of_left_le (le_mul_of_one_le_right (by positivity) ((one_le_div hb).mpr hba))
  · apply min_le_of_right_le
    have eq : (h:ℝ) / b = a * (a/b) := by rw [← mul_div_assoc,hsq]
    change ((h:ℝ)/b)^(2*α) ≤ _
    rw [eq,Real.mul_rpow hA.le (div_nonneg hA.le hb.le)]
    have he : a^(2*α) = (h:ℝ)^α := by
      unfold a
      rw [← Real.rpow_mul hp.le,show (1:ℝ)/2*(2*α) = α by ring]
    rw [he]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge (div_pos hA hb) ((div_le_one hb).mpr hab)
        (by linarith : (1:ℝ) ≤ 2*α)).trans_eq (Real.rpow_one _)) (by positivity)

theorem reciprocal_sum (m : ℕ) :
    ∑ j ∈ range m, 1 / (1 + ((m-1-j:ℕ):ℝ)) = Boundary.harmonic m := by
  rw [sum_range_reflect (fun j => 1/(1+(j:ℝ)))]
  have h : Icc 1 m = Ico 1 (m+1) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [Boundary.harmonic,h,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [Nat.cast_add,Nat.cast_one]

def layerGap (h N : ℕ) := h - Nat.log 2 N + 5

theorem compare_deficit (h N j : ℕ) :
    1 + (h+3-1-j) ≤ layerGap h N * (1+deficit N j) := by
  unfold layerGap deficit
  have hok : 0 ≤ (h - Nat.log 2 N) * (Nat.log 2 N - j - 2) := Nat.zero_le _
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

theorem reciprocal_deficit (h N : ℕ) :
    (∑ j ∈ range (h+3), 1 / (1+(deficit N j:ℝ))) ≤
      layerGap h N * Boundary.harmonic (h+3) := by
  rw [← reciprocal_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast compare_deficit h N j

theorem harmonic_layers (n : ℕ) :
    Boundary.harmonic (H n + 3) ≤ (ell n:ℝ) + 2 := by
  have h : H n + 3 < 2^(ell n + 2) := by
    rw [pow_add]
    have := height_lt n
    omega
  simpa using Boundary.harmonic_le_of_lt_pow h

theorem layer_sum (ha : (1:ℝ)/2 ≤ α) (n N : ℕ) :
    (∑ j ∈ range (H n + 3), profile (H n) α (deficit N j)) ≤
      (H n:ℝ)^(α+1/2) * (layerGap (H n) N * ((ell n:ℝ)+2)) := by
  apply le_trans (sum_le_sum (fun j _ => profile_le (H_pos n) ha (deficit N j)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((reciprocal_deficit _ _).trans (mul_le_mul_of_nonneg_left (harmonic_layers n) (by positivity)))
    (by positivity)

theorem H_shift (α : ℝ) (n : ℕ) :
    (H n:ℝ)^(α+1/2) = (H n:ℝ) * (H n:ℝ)^(α-1/2) := by
  have := H_pos n
  rw [show α+1/2 = 1+(α-1/2) by ring,Real.rpow_add (by positivity),Real.rpow_one]

def loop (h : ℕ) := range (h+3)

/-- From per-layer base-ring gate counts to word costs, with generation charged separately. -/
theorem layers_to_words (ha : (1:ℝ)/2 ≤ α)
    {k : ℝ} (hk : 0 ≤ k) (hlen : e*r*N ≤ 33*S)
    (counts : ℕ → ℕ)
    (hstep : ∀ j ∈ loop (H n),
      (counts j:ℝ)*H n ≤ k*(e:ℝ)*r*N*profile (H n) α (deficit N j)) :
    ((∑ j ∈ loop (H n), counts j : ℕ):ℝ) ≤
      33*k*S*(H n:ℝ)^(α-1/2)*layerGap (H n) N*((ell n:ℝ)+2) := by
  have hs := sum_le_sum hstep
  rw [← sum_mul, ← mul_sum] at hs
  have hh := H_pos n
  have hlen' : (e:ℝ)*r*N ≤ 33*S := by exact_mod_cast hlen
  rw [Nat.cast_sum]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < H n by positivity)
  refine hs.trans ?_
  have hl := layer_sum ha n N
  rw [H_shift] at hl
  calc
    _ ≤ k * (33*S) * ((H n:ℝ) * (H n:ℝ)^(α-1/2) *
        (layerGap (H n) N * ((ell n:ℝ)+2))) := by
      rw [show k*(e:ℝ)*r*N = k*((e:ℝ)*r*N) by ring]
      apply le_trans (mul_le_mul_of_nonneg_left hl (by positivity))
      gcongr
    _ = _ := by ring

end BSV2.Cost

