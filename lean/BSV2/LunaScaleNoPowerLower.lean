import BSV2.UnitStepMain

/-! A single unit-step program refutes every fixed positive power lower bound. -/
namespace BSV2.RAM.Machine.UnitStep
open Filter Asymptotics Real

/-- Two little-o estimates give simultaneous strict bounds and exclude infinitely
many violations of either bound. -/
theorem two_littleO_bounds {f g f' g' : ℕ → ℝ}
    (h : f =o[atTop] g) (h' : f' =o[atTop] g')
    (hg : ∀ᶠ n in atTop, 0 < g n) (hg' : ∀ᶠ n in atTop, 0 < g' n) :
    ¬ (g =O[atTop] f) ∧ ¬ (g' =O[atTop] f') ∧
    ∀ c : ℝ, 0 < c →
      (∀ᶠ n in atTop, f n < c*g n ∧ f' n < c*g' n) ∧
      ¬ ∃ᶠ n in atTop, c*g n ≤ f n ∨ c*g' n ≤ f' n := by
  have strict {u v : ℕ → ℝ} (hu : u =o[atTop] v)
      (hv : ∀ᶠ n in atTop, 0 < v n) (c : ℝ) (hc : 0 < c) :
      ∀ᶠ n in atTop, u n < c*v n := by
    filter_upwards [hu.def (half_pos hc), hv] with n hn hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hn
    exact (le_abs_self _).trans_lt (hn.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp))
  have hn : ∃ᶠ n in atTop, g n ≠ 0 := (hg.mono fun _ hn => hn.ne').frequently
  have hn' : ∃ᶠ n in atTop, g' n ≠ 0 := (hg'.mono fun _ hn => hn.ne').frequently
  refine ⟨(fun hh => isLittleO_irrefl hn (hh.trans_isLittleO h)),
    (fun hh => isLittleO_irrefl hn' (hh.trans_isLittleO h')), fun c hc => ?_⟩
  have hs : ∀ᶠ n in atTop, f n < c*g n ∧ f' n < c*g' n :=
    (strict h hg c hc).and (strict h' hg' c hc)
  refine ⟨hs, Filter.not_frequently.mpr ?_⟩
  filter_upwards [hs] with n hn
  exact not_or.mpr ⟨not_le.mpr hn.1, not_le.mpr hn.2⟩

/-- The same correct program works for every positive exponent and constant. -/
theorem uniform_no_power_lower {b : ℕ} (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), Solves b K R P ∧
      ∀ δ : ℝ, 0 < δ →
        ¬ ((fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^δ) =O[atTop]
          (fun n => (worstTime b K R P n:ℝ))) ∧
        ¬ ((fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^δ) =O[atTop]
          (fun n => (worstTime b K R P n:ℝ))) ∧
        ∀ c : ℝ, 0 < c →
          (∀ᶠ n in atTop,
            (worstTime b K R P n:ℝ) < c*((n.sqrt:ℝ)*(H n:ℝ)^δ) ∧
            (worstTime b K R P n:ℝ) < c*(Real.sqrt n * (Real.logb 2 n)^δ)) ∧
          ¬ ∃ᶠ n in atTop,
            c*((n.sqrt:ℝ)*(H n:ℝ)^δ) ≤ (worstTime b K R P n:ℝ) ∨
            c*(Real.sqrt n * (Real.logb 2 n)^δ) ≤ (worstTime b K R P n:ℝ) := by
  obtain ⟨K,R,_,P,_,hp,_,_,_,_,ht⟩ := uniform hb
  refine ⟨K,R,P,hp,fun δ hd => ?_⟩
  have hg : ∀ᶠ n : ℕ in atTop, 0 < (n.sqrt:ℝ)*(H n:ℝ)^δ := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have := Cost.H_pos n
    have := Nat.sqrt_pos.mpr hn
    positivity
  have hg' : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n * (Real.logb 2 n)^δ := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hl : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have h := two_littleO_bounds (ht δ hd).2 (ht δ hd).1 hg hg'
  exact ⟨h.1,h.2.1,h.2.2⟩

end BSV2.RAM.Machine.UnitStep

