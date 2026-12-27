import BSV2.LunaMovesAPRPairInject

/-! Charge the positive real twists of the distinct mixed characters to
the whole nonprincipal overrun. -/
namespace BSV2.Primes
open Finset Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable section
open scoped Classical
variable {d r X : ℕ} [NeZero d] [NeZero r]

theorem mixed_overrun (hc : d.Coprime r) :
    (∑ n ∈ Icc 1 X, Λ n * mixValue d r n) ≤ overrun X (d*r) := by
  rw [mixed_sum]
  refine (sum_le_sum fun χ hχ => sum_le_sum fun ρ hρ => ?_).trans
    (mixed_nonprincipal_sum X hc)
  exact le_max_right ..

theorem pair_weight_overrun (hc : d.Coprime r) :
    θ X ≤ θ (d*r:ℕ) + overrun X (d*r) + ((d:ℝ)+r) * (ψ X - θ X)
      + log X * (score d X + score r X) := by
  have ht := sum_le_sum (s:=Icc 1 X) fun n _ =>
    mul_le_mul_of_nonneg_left (mix_lower (d:=d) (r:=r) n) (vonMangoldt_nonneg (n:=n))
  simp only [mul_add,sum_add_distrib] at ht
  have h1 := (theta_split (d*r) X).trans (add_le_add_right ht _)
  linarith only [h1,mixed_overrun (X:=X) (d:=d) (r:=r) hc,
    weighted_prize d X,weighted_prize r X]

theorem pair_rich_of_overrun {X W b : ℕ} (hX : X = 2^(2*b)) (hlarge : 7 ≤ X)
    (hw : 128*W*(2*b) ≤ 2^b) (hs : Squarefree W)
    (he : overrun X W ≤ (X:ℝ)/8) : PairRich W X := by
  rintro a c rfl
  have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hs.ne_zero)
  have hc := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero c := ⟨hc.ne'⟩
  have h1 := pair_weight_overrun (X:=X) (Nat.coprime_of_squarefree_mul hs)
  have h2 := chebyshev_losses hX hlarge hw ha hc rfl
  have h3 := (mul_le_mul_of_nonneg_left ln_two_lower
    (Nat.cast_nonneg (α:=ℝ) X)).trans (psi_ge_of_seven_le hlarge)
  linarith only [h1,h2,h3,he,theta_le_psi X,Nat.cast_nonneg (α:=ℝ) X]

end
end BSV2.Primes

