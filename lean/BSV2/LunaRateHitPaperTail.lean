import BSV2.LunaRateHitPaperCount

/-! The exponential tail in the literal hit test. -/
namespace BSV2.SparseCount.PaperHit
open Real
noncomputable section

variable {G ell : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

theorem paperBlock_exp (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (J : Finset (Fin G)) (hJ : 0 < J.card) :
    ((paperBlock w ell J).card:ℝ) * exp ((64:ℝ)^2 * ell / 2) ≤
      Fintype.card (Address I) := by
  have h := exp_tail w hw J (line ell J.card) (2048*ell) hJ (line_sep ..)
  have he : ((2048*ell:ℕ):ℝ) = (64:ℝ)^2 * ell / 2 := by push_cast; ring
  rw [← hits_eq_paperBlock, ← he]
  exact h

theorem paperBlock_fraction [∀ i, Nonempty (I i)] (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (J : Finset (Fin G)) (hJ : 0 < J.card) :
    ((paperBlock w ell J).card:ℝ) / Fintype.card (Address I) ≤
      exp (-((64:ℝ)^2 * ell / 2)) := by
  have hN : (0:ℝ) < Fintype.card (Address I) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Address I))
  rw [div_le_iff₀ hN]
  calc
    _ ≤ (Fintype.card (Address I):ℝ) / exp ((64:ℝ)^2 * ell / 2) :=
      (le_div_iff₀ (exp_pos _)).mpr (paperBlock_exp w hw J hJ)
    _ = _ := by rw [exp_neg, div_eq_mul_inv, mul_comm]

end
end BSV2.SparseCount.PaperHit

