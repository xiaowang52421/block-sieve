import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A one-sided prime supply argument. Pair coprime divisors d,r of a
squarefree modulus. Products of nonprincipal characters from the two
factors are nonprincipal, and positive exceptional-zero terms can be
dropped from an upper bound. -/
namespace BSV2.Primes
open Finset DirichletCharacter
noncomputable section
open scoped Classical

abbrev Char (m : ℕ) := DirichletCharacter ℂ m
def nonprincipal (m : ℕ) := (univ : Finset (Char m)).erase 1
variable {d r n : ℕ}

def mixed (χ : Char d) (ρ : Char r) : Char (d*r) :=
  changeLevel (d.dvd_mul_right r) χ * changeLevel (r.dvd_mul_left d) ρ

theorem mixed_ne [NeZero d] (hc : d.Coprime r) {χ : Char d} (hχ : χ ≠ 1) (ρ : Char r) :
    mixed χ ρ ≠ 1 := by
  intro h
  have he : changeLevel (d.dvd_mul_right r) χ =
      changeLevel (r.dvd_mul_left d) ρ⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left h
  have hg := χ.factorsThrough_gcd _ he
  rw [hc.gcd_eq_one,factorsThrough_one_iff] at hg
  exact hχ hg

theorem mixed_at (χ : Char d) (ρ : Char r) (hn : n.Coprime (d*r)) :
    mixed χ ρ (n : ZMod (d*r)) = χ n * ρ n := by
  let z := ZMod.unitOfCoprime n hn
  have hz : (z : ZMod (d*r)) = n := rfl
  rw [← hz,mixed,MulChar.mul_apply,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,
    hz,ZMod.cast_natCast (d.dvd_mul_right r), ZMod.cast_natCast (r.dvd_mul_left d)]

theorem nonprincipal_card [NeZero d] : (nonprincipal d).card ≤ d := by
  apply (card_le_univ _).trans
  rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le _

def prize (d n : ℕ) : ℝ := if (n : ZMod d) = 1 then d.totient else 0

theorem prize_nonneg (d n : ℕ) : 0 ≤ prize d n := by
  unfold prize
  split <;> positivity

theorem nonprincipal_sum [NeZero d] (hn : n.Coprime d) :
    (∑ χ ∈ nonprincipal d, χ n) = ((prize d n:ℝ):ℂ)-1 := by
  have h := sum_erase_add univ (fun χ : Char d => χ (n:ZMod d)) (mem_univ 1)
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hn),
    sum_characters_eq] at h
  rw [eq_sub_iff_add_eq]
  exact h.trans (by unfold prize; split <;> simp_all)

def mixValue (d r n : ℕ) : ℝ :=
  ∑ χ ∈ nonprincipal d, ∑ ρ ∈ nonprincipal r, (mixed χ ρ (n:ZMod (d*r))).re

theorem mix_at [NeZero d] [NeZero r] (hn : n.Coprime (d*r)) :
    mixValue d r n = (prize d n-1)*(prize r n-1) := by
  rw [mixValue]
  simp only [← Complex.re_sum,mixed_at _ _ hn,← mul_sum,← sum_mul,
    nonprincipal_sum (hn.of_dvd_right (dvd_mul_right d r)),
    nonprincipal_sum (hn.of_dvd_right (dvd_mul_left r d))]
  simp

theorem mix_zero (hn : ¬n.Coprime (d*r)) : mixValue d r n = 0 := by
  have hu := mt (ZMod.isUnit_iff_coprime n (d*r)).mp hn
  simp only [mixValue,MulChar.map_nonunit _ hu,Complex.zero_re,sum_const_zero]

theorem mix_lower [NeZero d] [NeZero r] (n : ℕ) :
    (if n.Prime ∧ d*r < n then (1:ℝ) else 0) ≤
      mixValue d r n + prize d n + prize r n := by
  have hd := prize_nonneg d n
  have hr := prize_nonneg r n
  by_cases h : n.Coprime (d*r)
  · rw [mix_at h]
    split <;> nlinarith
  · have he : ¬(n.Prime ∧ d*r < n) := by
      rintro ⟨hp,hl⟩
      exact h (hp.coprime_iff_not_dvd.mpr (fun hdiv =>
        hl.not_ge (Nat.le_of_dvd (NeZero.pos _) hdiv)))
    rw [ite_eq_right he,mix_zero h]
    positivity

end
end BSV2.Primes
