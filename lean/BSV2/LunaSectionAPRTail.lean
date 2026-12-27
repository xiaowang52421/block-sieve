import BSV2.LunaSectionAPRTailCount

/-! Uniform tail estimate for subproducts with diluted large divisors. -/
namespace BSV2.Primes
open Finset Filter
noncomputable section
open scoped Classical

private theorem height_cube_bound : ∀ᶠ t : ℕ in atTop, (height t + 1)^3 ≤ t^9 := by
  filter_upwards [exponent_fits 1 (by decide), eventually_ge_atTop 1] with t he ht
  have hs : 6 ≤ span t := by
    have hb := bit_pos t
    have hm : 8*t ≤ span t := Nat.le_mul_of_pos_right _ hb
    omega
  have hm := Nat.mul_le_mul_right (span t) hs
  have hh : height t + 1 ≤ t^3 := by
    simp only [one_mul, pow_two] at he
    unfold height
    omega
  calc
    _ ≤ (t^3)^3 := Nat.pow_le_pow_left hh 3
    _ = _ := by ring

private theorem bits_power_bound (t : ℕ) : t^12 ≤ 2^(12*bits t) := by
  calc
    _ ≤ (2^bits t)^12 := Nat.pow_le_pow_left (bit_upper t).le 12
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

private theorem tail_absorb (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, 64*C*(height t + 1)^3 ≤ 2^(12*bits t) := by
  filter_upwards [height_cube_bound, eventually_ge_atTop (max (64*C) 1)] with t hh ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htC : 64*C ≤ t := (le_max_left _ _).trans ht
  have ht3 : t ≤ t^3 := by
    calc
      _ = t*1*1 := by simp
      _ ≤ t*t*t := Nat.mul_le_mul (Nat.mul_le_mul_left t ht1) ht1
      _ = _ := by ring
  calc
    _ ≤ (64*C)*t^9 := Nat.mul_le_mul_left _ hh
    _ ≤ t^3*t^9 := Nat.mul_le_mul_right _ (htC.trans ht3)
    _ = t^12 := by ring
    _ ≤ _ := bits_power_bound t

theorem tail_sum_bound (hm : MeanBound) :
    ∀ᶠ t : ℕ in atTop, ∀ W : ℕ, 0 < W → W ≤ 2^span t →
      (∀ c, cutoff t < c → 2^(12*bits t) *
        (W.divisors.filter fun D => c ∣ D).card ≤ W.divisors.card) →
      ∑ D ∈ W.divisors, tailBill (2^height t) (cutoff t) D ≤
        (W.divisors.card:ℝ) * ((2^height t:ℕ):ℝ)/64 := by
  obtain ⟨C,hC⟩ := hm
  filter_upwards [tail_absorb C, eventually_ge_atTop 1] with t ht ht1
  intro W hW hw hd
  have hp : 0 < height t := by
    unfold height
    have := span_lower t
    omega
  have hX : 2 ≤ 2^height t :=
    (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hp)
  have hW6 : W^6 ≤ 2^height t := by
    calc
      _ ≤ (2^span t)^6 := Nat.pow_le_pow_left hw 6
      _ = 2^(span t*6) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold height; omega)
  have hs := tail_scaled (X:=2^height t) (Y:=cutoff t) hW hd
  have hc := hC (2^height t) W (height t) rfl hX hW hW6
  have ha : (64:ℝ)*C*((height t:ℝ)+1)^3 ≤ ((2^(12*bits t):ℕ):ℝ) := by
    exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((2^(12*bits t):ℕ):ℝ) by positivity)
  calc
    _ ≤ (W.divisors.card:ℝ) * (∑ c ∈ Icc 1 W, bill (2^height t) c) := hs
    _ ≤ (W.divisors.card:ℝ) * ((C:ℝ) * ((2^height t:ℕ):ℝ) * ((height t:ℝ)+1)^3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((W.divisors.card:ℝ) * ((2^height t:ℕ):ℝ) / 64) *
        (64*(C:ℝ)*((height t:ℝ)+1)^3) := by ring
    _ ≤ ((W.divisors.card:ℝ) * ((2^height t:ℕ):ℝ) / 64) *
        ((2^(12*bits t):ℕ):ℝ) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

end
end BSV2.Primes

