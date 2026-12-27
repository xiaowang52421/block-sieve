import BSV2.APRCharacters

/-! Weighted form of the complementary-divisor argument. The exceptional
term will be discarded only *after* taking the real part. Prime powers
are paid for using the ordinary, untwisted Chebyshev functions. -/
namespace BSV2.Primes
open Finset Real Chebyshev
open ArithmeticFunction hiding log id
noncomputable section
open scoped Classical
variable {d r W X : ℕ}

def twisted (X : ℕ) (χ : Char W) : ℝ :=
  ∑ n ∈ Icc 1 X, Λ n * (χ (n:ZMod W)).re

/-- A one-sided estimate, with the constants independent of the conductor. -/
def OneSided : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {W : ℕ} [NeZero W] {χ : Char W}, χ ≠ 1 →
    ∀ {X : ℕ}, 3 ≤ X → (W:ℝ) ≤ exp (√(log X)) →
    twisted X χ ≤ C * (X * exp (-(a * √(log X))))

def inClass (d X : ℕ) :=
  (Icc 1 X).filter fun q : ℕ => q.Prime ∧ (q : ZMod d) = 1

def score (d X : ℕ) : ℝ := d * ((inClass d X).card : ℝ)

theorem score_nonneg (d X : ℕ) : 0 ≤ score d X := by unfold score; positivity

theorem mixed_sum (d r X : ℕ) :
    (∑ n ∈ Icc 1 X, Λ n * mixValue d r n) =
    ∑ χ ∈ nonprincipal d, ∑ ρ ∈ nonprincipal r, twisted X (mixed χ ρ) := by
  simp only [mixValue,twisted,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mixed_bound [NeZero d] [NeZero r] (hc : d.Coprime r)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ χ : Char (d*r), χ ≠ 1 → twisted X χ ≤ B) :
    (∑ n ∈ Icc 1 X, Λ n * mixValue d r n) ≤ (d*r:ℕ) * B := by
  rw [mixed_sum]
  have hh : ∀ χ ∈ nonprincipal d, ∀ ρ ∈ nonprincipal r, twisted X (mixed χ ρ) ≤ B :=
    fun _ hχ ρ _ => h _ (mixed_ne hc (mem_erase.mp hχ).1 ρ)
  refine (sum_le_sum (fun χ hχ => sum_le_sum (hh χ hχ))).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul nonprincipal_card
    nonprincipal_card)) hb

theorem Icc_one (X : ℕ) : Icc 1 X = Ioc 0 X := by
  ext n
  simp only [mem_Icc,mem_Ioc]
  omega

theorem prize_le (d n : ℕ) : prize d n ≤ d := by
  unfold prize
  split
  · exact_mod_cast Nat.totient_le _
  · positivity

theorem weighted_prize (d X : ℕ) :
    (∑ n ∈ Icc 1 X, Λ n * prize d n) ≤
      log X * score d X + (d:ℝ) * (ψ X - θ X) := by
  have hp : (∑ n ∈ inClass d X, log X * (d:ℝ)) = log X * score d X := by
    rw [sum_const,nsmul_eq_mul,score]
    ring
  rw [← hp,psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,← Icc_one,
    inClass,sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hl := vonMangoldt_nonneg (n:=n)
  have hn1 := (mem_Icc.mp hn).1
  by_cases h : n.Prime
  · simp only [h,true_and,not_true_eq_false,ite_false,mul_zero,add_zero]
    split
    next he =>
      apply mul_le_mul _ (prize_le _ _) (prize_nonneg _ _)
      · exact log_nonneg (by exact_mod_cast hn1.trans (mem_Icc.mp hn).2)
      · exact vonMangoldt_le_log.trans (log_le_log (by positivity)
          (Nat.cast_le.mpr (mem_Icc.mp hn).2))
    next he => simp [prize,he]
  · simp only [h,false_and,ite_false,not_false_eq_true,ite_true,zero_add]
    rw [mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (prize_le _ _) hl

theorem theta_split (W X : ℕ) :
    θ X ≤ θ W + ∑ n ∈ Icc 1 X, Λ n * (if n.Prime ∧ W < n then (1:ℝ) else 0) := by
  simp only [theta,Nat.floor_natCast,← Icc_one]
  have hs := sum_filter_add_sum_filter_not ((Icc 1 X).filter Nat.Prime)
    (fun n => n ≤ W) (fun n => log n)
  rw [← hs]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_filter,mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1.1,hn.2⟩,hn.1.2⟩
    · exact fun n hn _ => log_nonneg (Nat.one_le_cast.mpr
        (mem_Icc.mp (mem_filter.mp hn).1).1)
  · rw [filter_filter,sum_filter]
    apply le_of_eq
    refine sum_congr rfl fun n _ => ?_
    simp only [not_le,mul_ite,mul_one,mul_zero]
    split
    next h => exact (vonMangoldt_apply_prime h.1).symm
    rfl

theorem pair_weight [NeZero d] [NeZero r] (hc : d.Coprime r)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ χ : Char (d*r), χ ≠ 1 → twisted X χ ≤ B) :
    θ X ≤ θ (d*r:ℕ) + (d*r:ℕ) * B + ((d:ℝ)+r) * (ψ X - θ X)
      + log X * (score d X + score r X) := by
  have ht := sum_le_sum (s:=Icc 1 X) fun n _ =>
    mul_le_mul_of_nonneg_left (mix_lower (d:=d) (r:=r) n) (vonMangoldt_nonneg (n:=n))
  simp only [mul_add,sum_add_distrib] at ht
  have h1 := (theta_split (d*r) X).trans (add_le_add_right ht _)
  linarith only [h1,mixed_bound hc hb h,weighted_prize d X,weighted_prize r X]

end
end BSV2.Primes
