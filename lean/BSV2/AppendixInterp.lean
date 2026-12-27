import BSV2.AppendixTail

/-!
A division-free binomial interpolant on a consecutive interval. Its forward
difference equals (ζ-1) times the previous interpolant. This replaces the
formal negative power in the paper by finite Pascal identities.
-/
namespace BSV2.Appendix
open Finset
variable {K : Type} [CommRing K] {u d x : ℕ}

def coeff (ζ : K) (u : ℕ) : ℕ → ℕ → K
  | 0, i => if i=0 then ζ^u else 0
  | d+1, 0 => ζ^u - (ζ-1)*∑ i ∈ range (d+1), coeff ζ u d i * (u.choose (i+1):K)
  | d+1, i+1 => (ζ-1)*coeff ζ u d i

def series (ζ : K) (u d x : ℕ) :=
  ∑ i ∈ range (d+1), coeff ζ u d i * (x.choose i:K)

theorem series_zero (ζ : K) (u x : ℕ) : series ζ u 0 x = ζ^u := by
  simp [series,coeff]

theorem series_succ (ζ : K) (u d x : ℕ) :
    series ζ u (d+1) x = (ζ-1) * (∑ i ∈ range (d+1), coeff ζ u d i * (x.choose (i+1):K)) +
      (ζ^u - (ζ-1) * ∑ i ∈ range (d+1), coeff ζ u d i * (u.choose (i+1):K)) := by
  rw [series,sum_range_succ']
  simp only [coeff,Nat.choose_zero_right,Nat.cast_one,mul_one,mul_sum,mul_assoc]

theorem series_start (ζ : K) (u d : ℕ) : series ζ u d u = ζ^u := by
  cases d with
  | zero => exact series_zero .. 
  | succ d => rw [series_succ]; ring

theorem series_diff (ζ : K) (u d x : ℕ) :
    series ζ u (d+1) (x+1) = series ζ u (d+1) x + (ζ-1)*series ζ u d x := by
  rw [series_succ,series_succ,series]
  simp only [Nat.choose_succ_succ',Nat.cast_add,mul_add,sum_add_distrib]
  ring

theorem series_local (ζ : K) (u d j : ℕ) (hj : j ≤ d) :
    series ζ u d (u+j) = ζ^(u+j) := by
  induction d generalizing j with
  | zero =>
    rw [show j=0 by omega,Nat.add_zero,series_start]
  | succ d ih =>
    induction j with
    | zero => exact series_start .. 
    | succ j ihj =>
      rw [← Nat.add_assoc,series_diff,ihj (by omega),ih j (by omega),pow_succ ζ (u+j)]
      ring

theorem series_exact (ζ : K) (h1 : u ≤ x) (h2 : x ≤ u+d) : series ζ u d x = ζ^x := by
  have h := series_local ζ u d (x-u) (by omega)
  rwa [Nat.add_sub_of_le h1] at h

/-- Product of the membership indicators, summed over all subsets of size i. -/
theorem subsets_binomial {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) (i : ℕ) (z : K) :
    (∑ T : Finset A, (if T.card = i then z else 0) *
        ∏ a ∈ T, (if a ∈ S then (1:K) else 0)) = z*(S.card.choose i:K) := by
  calc
    _ = ∑ T : Finset A, if T ∈ powersetCard i S then z else 0 := by
      refine sum_congr rfl fun T _ => ?_
      have hiff : (∀ x ∈ T, x ∈ S) ↔ T ⊆ S := Iff.rfl
      simp only [prod_ite_zero,prod_const_one,hiff,mem_powersetCard]
      split_ifs <;> simp_all
    _ = _ := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          card_powersetCard,mul_comm]

end BSV2.Appendix
