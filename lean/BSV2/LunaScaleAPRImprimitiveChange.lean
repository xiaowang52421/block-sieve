import BSV2.APRSharp
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Passing from a primitive character to a multiple of its level changes only
the prime powers and primes dividing the larger level. -/
namespace BSV2.Primes
open Finset Chebyshev
open ArithmeticFunction hiding log id
open DirichletCharacter
noncomputable section
open scoped Classical
variable {c W X : ℕ}

private theorem changed_at_prime [NeZero W] (h : c ∣ W) (χ : Char c)
    {n : ℕ} (hp : n.Prime) (hn : W < n) :
    (changeLevel h χ) (n : ZMod W) = χ (n : ZMod c) := by
  have hc : n.Coprime W := hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd (NeZero.pos W) hd).not_gt hn)
  let z := ZMod.unitOfCoprime n hc
  have hz : (z : ZMod W) = n := rfl
  rw [← hz, changeLevel_eq_cast_of_dvd, hz, ZMod.cast_natCast h]

private theorem re_bounds {d : ℕ} [NeZero d] (χ : Char d) (n : ℕ) :
    -1 ≤ (χ (n : ZMod d)).re ∧ (χ (n : ZMod d)).re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))

private def discarded (W n : ℕ) : ℝ :=
  (if n.Prime ∧ n ≤ W then Λ n else 0) + (if ¬n.Prime then Λ n else 0)

private theorem theta_nat_sum (W : ℕ) :
    θ W = ∑ n ∈ Icc 1 W, if n.Prime then Λ n else 0 := by
  simp only [theta, Nat.floor_natCast, ← Icc_one, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime
  · simp only [hn, ↓reduceIte, vonMangoldt_apply_prime hn]
  · simp only [hn, ↓reduceIte]

private theorem discarded_le (W X : ℕ) :
    (∑ n ∈ Icc 1 X, discarded W n) ≤ θ W + (ψ X - θ X) := by
  rw [theta_nat_sum W, psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    ← Icc_one, sum_filter]
  simp only [discarded, sum_add_distrib]
  apply add_le_add _ le_rfl
  rw [← sum_filter, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1,hn.2.2⟩,hn.2.1⟩
  · exact fun _ _ _ => vonMangoldt_nonneg (n:=_)

private theorem changed_point {c W : ℕ} [NeZero W] [NeZero c]
    (h : c ∣ W) (χ : Char c) (n : ℕ) :
    Λ n * ((changeLevel h χ) (n : ZMod W)).re ≤
      Λ n * (χ (n : ZMod c)).re + 2 * discarded W n := by
  by_cases ht : n.Prime ∧ W < n
  · rw [changed_at_prime h χ ht.1 ht.2]
    have hd : discarded W n = 0 := by
      simp only [discarded, ht.1, show ¬ n ≤ W by omega, and_false,
        not_true_eq_false, ↓reduceIte, add_zero]
    rw [hd]
    simp only [mul_zero, add_zero, le_refl]
  · have hd : discarded W n = Λ n := by
      by_cases hp : n.Prime
      · have hn : n ≤ W := by
          by_contra! hn
          exact ht ⟨hp,hn⟩
        simp only [discarded, hp, hn, and_self, not_true_eq_false, ↓reduceIte, add_zero]
      · simp only [discarded, hp, false_and, not_false_eq_true, ↓reduceIte, zero_add]
    rw [hd]
    have ha := (re_bounds (changeLevel h χ) n).2
    have hb := (re_bounds χ n).1
    calc
      _ ≤ Λ n * ((χ (n : ZMod c)).re + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) (vonMangoldt_nonneg (n:=_))
      _ = _ := by ring

private theorem twisted_changed_le {c W X : ℕ} [NeZero W] [NeZero c]
    (h : c ∣ W) (χ : Char c) :
    twisted X (changeLevel h χ) ≤ twisted X χ + 2*(θ W + (ψ X - θ X)) := by
  unfold twisted
  calc
    (∑ n ∈ Icc 1 X, Λ n * ((changeLevel h χ) (n : ZMod W)).re) ≤
        ∑ n ∈ Icc 1 X, (Λ n * (χ (n : ZMod c)).re + 2 * discarded W n) :=
      sum_le_sum fun n _ => changed_point h χ n
    _ = (∑ n ∈ Icc 1 X, Λ n * (χ (n : ZMod c)).re) +
        2*(∑ n ∈ Icc 1 X, discarded W n) := by
      rw [sum_add_distrib, ← mul_sum]
    _ ≤ (∑ n ∈ Icc 1 X, Λ n * (χ (n : ZMod c)).re) + 2*(θ W + (ψ X - θ X)) :=
      add_le_add_right
        (mul_le_mul_of_nonneg_left (discarded_le W X) (by norm_num : (0:ℝ) ≤ 2)) _

theorem twisted_change_bound {c W X : ℕ} [NeZero W] [NeZero c]
    (h : c ∣ W) (χ : Char c) :
    plusTwist X (DirichletCharacter.changeLevel h χ) ≤
      plusTwist X χ + 2*(θ W + (ψ X - θ X)) := by
  have he : 0 ≤ 2*(θ W + (ψ X - θ X)) :=
    mul_nonneg (by norm_num) (add_nonneg (theta_nonneg _) (sub_nonneg.mpr (theta_le_psi _)))
  unfold plusTwist
  exact max_le (add_nonneg (le_max_left ..) he)
    ((twisted_changed_le h χ).trans (add_le_add_left (le_max_right ..) _))

end
end BSV2.Primes









