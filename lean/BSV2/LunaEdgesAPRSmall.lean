import BSV2.LunaEdgesAPRSmallBounds

namespace BSV2.Primes
open Finset Real Filter Cost
noncomputable section
open scoped Classical

theorem bill_le_of_twists {X c : ℕ} {B : ℝ} (hc : 0 < c) (hb : 0 ≤ B)
    (h : ∀ χ : Char c, χ ≠ 1 → twisted X χ ≤ B) : bill X c ≤ (c:ℝ)*B := by
  let _ : NeZero c := ⟨hc.ne'⟩
  calc
    bill X c ≤ ∑ _χ ∈ primary c, B := by
      unfold bill
      apply sum_le_sum
      intro χ hχ
      exact max_le hb (h χ (mem_erase.mp (mem_filter.mp hχ).1).1)
    _ = ((primary c).card:ℝ)*B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (c:ℝ)*B := by
      apply mul_le_mul_of_nonneg_right _ hb
      apply Nat.cast_le.mpr
      exact (card_le_card (filter_subset ..)).trans nonprincipal_card

theorem small_bill (e : OneSided) :
    ∀ᶠ t : ℕ in atTop, ∀ D : ℕ,
      (∑ c ∈ D.divisors, if c ≤ cutoff t then bill (2^height t) c else 0) ≤
        ((2^height t:ℕ):ℝ)/32 := by
  obtain ⟨a,C,ha,hC,hest⟩ := e
  obtain ⟨K,hK,hKa⟩ := pick_K ha (2*C)
  have hKa' : 1 + |log (32*C)| ≤ a*K := by
    rw [show (32:ℝ)*C = 16*(2*C) by ring]
    exact hKa
  filter_upwards [small_height K] with t ht
  intro D
  let X := 2^height t
  let Y := cutoff t
  let g := 48*bits t^2
  have hg : 1 ≤ g := by dsimp [g]; have := bit_pos t; nlinarith
  have hY : 1 ≤ Y := by dsimp [Y,cutoff]; exact Nat.one_le_pow _ _ (by decide)
  have hY2 : Y^2 ≤ 2^g := by
    dsimp [Y,g,cutoff]
    rw [← pow_mul, show 24*bits t^2*2 = 48*bits t^2 by ring]
  have hh : 2*(K*g)^2 ≤ height t := ht
  have hX : 3 ≤ X := by
    have hh' : 2 ≤ height t := by
      have hp : 0 < (K*g)^2 := pow_pos (Nat.mul_pos (by omega) (by omega)) _
      omega
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hh')
  obtain ⟨hyexp,herr⟩ := small_control (X:=X) (Y:=Y) (g:=g) (K:=K)
    rfl hh hg hK hY hY2 ha hC hKa'
  let B := C*((X:ℝ)*exp (-(a*√(log X))))
  have hb : 0 ≤ B := by dsimp [B]; positivity
  let V := D.divisors.filter (fun c => c ≤ Y)
  have hv {c : ℕ} (hc : c ∈ V) : 0 < c ∧ c ≤ Y := by
    obtain ⟨hc,hy⟩ := mem_filter.mp hc
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hc)
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hc).2), hy⟩
  have hcard : V.card ≤ Y := by
    have hsub : V ⊆ Icc 1 Y := fun c hc => mem_Icc.mpr ⟨(hv hc).1,(hv hc).2⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hs : (∑ c ∈ D.divisors, if c ≤ cutoff t then bill (2^height t) c else 0) =
      ∑ c ∈ V, bill X c := by
    simp only [V, sum_filter, X, Y]
  rw [hs]
  calc
    _ ≤ ∑ _c ∈ V, (Y:ℝ)*B := by
      apply sum_le_sum
      intro c hc
      have hc' := hv hc
      let _ : NeZero c := ⟨hc'.1.ne'⟩
      have he : ∀ χ : Char c, χ ≠ 1 → twisted X χ ≤ B := by
        intro χ hχ
        exact hest hχ hX ((Nat.cast_le.mpr hc'.2).trans hyexp)
      exact (bill_le_of_twists hc'.1 hb he).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc'.2) hb)
    _ = (V.card:ℝ)*((Y:ℝ)*B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Y:ℝ)^2*B := by
      calc
        _ ≤ (Y:ℝ)*((Y:ℝ)*B) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hcard) (by positivity)
        _ = _ := by ring
    _ ≤ _ := herr

end
end BSV2.Primes


