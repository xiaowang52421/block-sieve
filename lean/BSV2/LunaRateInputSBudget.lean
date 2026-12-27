import BSV2.ResolutionContracts

namespace BSV2.RAM.AtResolution

open Cost Filter

variable {α : ℝ} {k l d : ℕ} {T U : ℕ → ℕ → ℕ}

theorem Budget.mono (h : Budget α k T)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S → U n S ≤ T n S) :
    Budget α k U := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [ht,hC] with n hn hc
  intro S hs
  exact (Nat.cast_le.mpr (hn S hs)).trans (hc S hs)

theorem Budget.raise (h : Budget α k T) (hl : k ≤ l) : Budget α l T := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  intro S hs
  exact (hn S hs).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ell_power n hl)
    (by unfold inputAmount; positivity))

theorem Budget.add (h : Budget α k T) (h' : Budget α l U) :
    Budget α (max k l) (fun n S => T n S + U n S) := by
  obtain ⟨C,hC⟩ := h.raise (le_max_left k l)
  obtain ⟨D,hD⟩ := h'.raise (le_max_right k l)
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n hc hd
  intro S hs
  simp only [Nat.cast_add]
  rw [add_mul, add_mul]
  exact add_le_add (hc S hs) (hd S hs)

theorem Budget.scale (h : Budget α k T) (d : ℕ) :
    Budget α k (fun n S => d*T n S) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨d*C,?_⟩
  filter_upwards [hC] with n hn
  intro S hs
  simp only [Nat.cast_mul]
  calc
    (d:ℝ) * (T n S : ℝ) ≤ (d:ℝ) * ((C:ℝ) * inputAmount n S α * (ell n : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hn S hs) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Budget.linear (α : ℝ) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S → T n S ≤ d*(n.sqrt+1)) :
    Budget α 0 T := by
  refine ⟨2*d,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hp
  intro S hs
  have h₁ : (T n S : ℝ) ≤ (d:ℝ)*((n.sqrt:ℝ)+1) := by
    exact_mod_cast hn S hs
  have h₂ : (n.sqrt:ℝ) ≤ inputAmount n S α := by
    unfold inputAmount
    have ha : 0 ≤ (S:ℝ) * (H n:ℝ)^(α-1/2) := by positivity
    have hb : 0 ≤ (n:ℝ)/(S:ℝ) := by positivity
    linarith
  have hm : (1:ℝ) ≤ (n.sqrt:ℝ) := by
    exact_mod_cast (Nat.sqrt_pos.mpr hp)
  simp only [pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (d:ℝ)*((n.sqrt:ℝ)+1) := h₁
    _ ≤ (d:ℝ)*(2*inputAmount n S α) := by gcongr; linarith
    _ = _ := by ring

end BSV2.RAM.AtResolution
