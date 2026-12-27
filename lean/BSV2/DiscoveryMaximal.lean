import BSV2.APRUniform

/-! The final successful index is within a factor two of the search bound. Every prime admitted for L is also admitted for 2L. -/
namespace BSV2.RAM
open Cost Filter Supply Finset
variable {n T L D i : ℕ}

theorem chosen_maximal (hi : i < D) (hp : 0 < i) (ht : T ≤ allPrimes i) :
    i ≤ chosen T D := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [chosen]
    split
    · omega
    next h =>
      have hne : i ≠ D := by
        intro he
        subst D
        exact h ⟨hp.ne',ht⟩
      exact ih (by omega)

theorem allPrimes_le_of_dvd (hL : 0 < L) (hD : 0 < D) (h : L ∣ D) :
    allPrimes L ≤ allPrimes D := by
  have hs : candidates L ⊆ candidates D := by
    intro q hq
    obtain ⟨hp,hd⟩ := (Primes.mem_candidates hL).mp hq
    exact (Primes.mem_candidates hD).mpr ⟨hp,hd.trans h⟩
  exact prod_le_prod_of_subset_of_one_le hs fun _ hq _ =>
    ((Primes.mem_candidates hD).mp hq).1.pos

theorem chosen_large (hl : 0 < chosen T D) : D ≤ 2*chosen T D := by
  rcases chosen_spec T D with hz|hh
  · exact (hl.ne' hz.1).elim
  by_contra! hd
  have ht := hh.2.2.trans (allPrimes_le_of_dvd hl (by positivity) (dvd_mul_left _ 2))
  have hm := chosen_maximal hd (by positivity) ht
  omega

theorem tight_limit (hL : 0 < tightParameter n) : sharpLimit n ≤ 2*tightParameter n := by
  by_cases hg : ell n^3 < H n ∧ 113 ≤ ell n
  · rw [tightParameter,ite_eq_left hg,sharpParameter] at hL ⊢
    exact chosen_large (D:=sharpLimit n) (T:=threshold n) hL
  · rw [tightParameter,ite_eq_right hg] at hL
    exact (Nat.lt_irrefl _ hL).elim

theorem tight_time_local (he : 0 < i) (hh : 2 ≤ H n) (hL : 0 < tightParameter n) :
    tightSetupTime n ≤ (H n*i*tightParameter n)^4 := by
  have he' := (tight_limit hL).trans (Nat.mul_le_mul_right (tightParameter n)
    (hh.trans (Nat.le_mul_of_pos_right _ he)))
  apply (tight_setup_bound n).trans
  apply le_trans _ (Nat.pow_le_pow_left he' 4)
  rw [sharpLimit,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BSV2.RAM
