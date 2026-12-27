import BSV2.RAMSelect
import BSV2.APRModulus
import BSV2.SeedDesign

/-! A search with the sharper cutoff. The scan returns its last successful
index. The witness need only lie strictly below the cutoff. -/
namespace BSV2.Cost
open Filter Real Asymptotics
noncomputable section

def sharpLimit (n : ℕ) := 2^(14*Primes.span (ell n))

def sharpParameter (n : ℕ) := RAM.chosen (RAM.threshold n) (sharpLimit n)

theorem sharpParameter_lt (n : ℕ) : sharpParameter n < sharpLimit n := by
  rcases RAM.chosen_spec (RAM.threshold n) (sharpLimit n) with h|h
  · change RAM.chosen _ _ < _
    rw [h.1]
    unfold sharpLimit
    positivity
  · exact h.2.1

theorem sharpParameter_ok {n : ℕ}
    (h : ∃ L : ℕ, 0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n) :
    0 < sharpParameter n ∧ n.sqrt^4 < Supply.allPrimes (sharpParameter n) ∧
      sharpParameter n+1 ≤ sharpLimit n := by
  obtain ⟨L,hL,ht,hu⟩ := h
  rcases RAM.chosen_spec (RAM.threshold n) (sharpLimit n) with h0|h1
  · have hh := h0.2 L (by omega) hL.ne'
    unfold RAM.threshold at hh
    omega
  · exact ⟨h1.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1.2.2, h1.2.1⟩

theorem bits_log_bound {t : ℕ} (ht : 0<t) :
    (Primes.bits t:ℝ)*Real.log 2 ≤ 2*Real.log ((t:ℝ)+1) := by
  have hp : (2:ℝ)^(Nat.log 2 t) ≤ (t:ℝ)+1 := by
    exact_mod_cast (show 2^(Nat.log 2 t) ≤ t+1 from
      (Nat.pow_log_le_self 2 ht.ne').trans (Nat.le_succ _))
  have h := Real.log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 t)) hp
  rw [Real.log_pow] at h
  have h' := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ (t:ℝ)+1 by exact_mod_cast (show 2 ≤ t+1 by omega))
  unfold Primes.bits
  push_cast
  linarith

theorem sharp_log_bound {n L : ℕ} (hu : L+1 ≤ sharpLimit n) :
    Real.log ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) := by
  have hu' : (L:ℝ)+1 ≤ (2:ℝ)^(14*Primes.span (ell n)) := by
    exact_mod_cast hu
  have h := Real.log_le_log (by positivity : (0:ℝ)<(L:ℝ)+1) hu'
  rw [Real.log_pow] at h
  have hb := bits_log_bound (ell_pos n)
  have hm := mul_le_mul_of_nonneg_left hb
    (show (0:ℝ) ≤ 112*(ell n:ℝ) by positivity)
  unfold Primes.span at h
  push_cast at h
  nlinarith only [h,hm]

theorem sharp_rank_log_bound {p n L : ℕ} [Fact p.Prime]
    (hL : 0<L) (hu : L+1 ≤ sharpLimit n) :
    Real.log (Seed.rank p L : ℝ) ≤
      453*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) := by
  have hr := Seed.rank_bounds (p:=p) hL
  have hr' : (Seed.rank p L:ℝ) ≤ 18*((L:ℝ)+1)^2 := by
    exact_mod_cast hr.2
  have h := Real.log_le_log (by exact_mod_cast hr.1) hr'
  rw [Real.log_mul (by norm_num : (18:ℝ) ≠ 0) (by positivity),Real.log_pow] at h
  have h18 : Real.log (18:ℝ) ≤ 5*Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  have he : (1:ℝ) ≤ (ell n:ℝ) := by exact_mod_cast ell_pos n
  have hl : 0 ≤ Real.log ((ell n:ℝ)+1) := Real.log_nonneg (by linarith)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ (ell n:ℝ)+1 by linarith)
  have h3 := mul_le_mul_of_nonneg_right he hl
  have h4 := sharp_log_bound hu
  norm_num only [Nat.cast_ofNat] at h
  nlinarith only [h,h18,h2,h3,h4]

theorem sharpParameter_log_bound (n : ℕ) :
    Real.log ((sharpParameter n:ℝ)+1) ≤
      224*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) :=
  sharp_log_bound (by have := sharpParameter_lt n; omega)

theorem sharpParameter_rank_log_bound {p n : ℕ} [Fact p.Prime]
    (h : ∃ L : ℕ, 0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n) :
    Real.log (Seed.rank p (sharpParameter n):ℝ) ≤
      453*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) :=
  sharp_rank_log_bound (sharpParameter_ok h).1 (sharpParameter_ok h).2.2

theorem sharp_log_bigO
    (hs : ∀ᶠ n : ℕ in atTop, ∃ L : ℕ,
      0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n) :
    (fun n : ℕ => Real.log ((sharpParameter n:ℝ)+1)) =O[atTop]
      (fun n => (ell n:ℝ)*Real.log ((ell n:ℝ)+1)) ∧
    ∀ p : ℕ, [Fact p.Prime] →
      (fun n : ℕ => Real.log (Seed.rank p (sharpParameter n):ℝ)) =O[atTop]
        (fun n => (ell n:ℝ)*Real.log ((ell n:ℝ)+1)) := by
  constructor
  · apply IsBigO.of_bound 224
    filter_upwards [] with n
    have hl : 0 ≤ Real.log ((ell n:ℝ)+1) := Real.log_nonneg (by
      have := ell_pos n
      exact_mod_cast (show 1 ≤ ell n+1 by omega))
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ sharpParameter n+1 by omega))),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hl)]
    simpa only [mul_assoc] using sharpParameter_log_bound n
  · intro p hp
    apply IsBigO.of_bound 453
    filter_upwards [hs] with n hn
    have hl : 0 ≤ Real.log ((ell n:ℝ)+1) := Real.log_nonneg (by
      have := ell_pos n
      exact_mod_cast (show 1 ≤ ell n+1 by omega))
    have hr := (Seed.rank_bounds (p:=p) (sharpParameter_ok hn).1).1
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hr)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) hl)]
    simpa only [mul_assoc] using sharpParameter_rank_log_bound (p:=p) hn

theorem searchCost_cubic {D : ℕ} (hD : 2 ≤ D) :
    RAM.searchCost D ≤ 65*D^3 := by
  have ha : D ≤ D^2 := by nlinarith
  have hb : D^2 ≤ D^3 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold RAM.searchCost
  nlinarith

theorem sharpLimit_pow (n : ℕ) : sharpLimit n ≤ 2^(112*(ell n)^2) := by
  have hb : Primes.bits (ell n) ≤ ell n := by
    unfold Primes.bits
    have := Nat.log_lt_self 2 (ell_pos n).ne'
    omega
  unfold sharpLimit
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  unfold Primes.span
  calc
    _ = 112 * ell n * Primes.bits (ell n) := by ring
    _ ≤ 112 * ell n * ell n := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem sharp_search_time : ∀ᶠ n : ℕ in atTop, RAM.searchCost (sharpLimit n) ≤ n.sqrt := by
  filter_upwards [short_absorb 343 2] with n hn
  have ht : 2 ≤ sharpLimit n := by
    have hp := Primes.span_lower (ell n)
    have he := ell_pos n
    unfold sharpLimit
    exact (show 2^1 ≤ 2^(14*Primes.span (ell n)) from
      Nat.pow_le_pow_right (by decide) (by omega))
  have he : 0 < (ell n)^2 := pow_pos (ell_pos n) _
  calc
    _ ≤ 65*(sharpLimit n)^3 := searchCost_cubic ht
    _ ≤ 2^7*(2^(112*(ell n)^2))^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (sharpLimit_pow n) _)
    _ = 2^(7+336*(ell n)^2) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ 2^(343*(ell n)^2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hn

end
end BSV2.Cost



