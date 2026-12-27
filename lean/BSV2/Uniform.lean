import BSV2.Transfer

/-! Quantifiers in the fixed-ε and single-algorithm conclusions. -/
namespace BSV2.Cost
open Filter Asymptotics Real Finset
variable {ε δ : ℝ} {b k K : ℕ} {t : ℕ → ℕ}

noncomputable def goalRate (ε : ℝ) (n : ℕ) := √(n:ℝ) * (Real.logb 2 n)^ε

theorem rate_compare (he : 0 ≤ ε) : target ε =O[atTop] goalRate ε := by
  apply IsBigO.of_bound 1
  filter_upwards [H_to_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with n h hn
  have hm : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le n
  have hh : (2:ℝ) ≤ H n := by exact_mod_cast h
  have hu : (H n:ℝ) ≤ Real.logb 2 n := by linarith [(log_n_bounds hn).1,size_lower hn]
  have hp : 0 ≤ Real.logb 2 n := by linarith
  unfold target goalRate
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  exact mul_le_mul hm (Real.rpow_le_rpow (by positivity) hu he) (by positivity) (by positivity)

theorem gap_little (h : δ < ε) : target δ =o[atTop] target ε := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [ell_absorb (sub_pos.mpr h) c⁻¹ 0] with n hn
  have hh := H_pos n
  rw [pow_zero,mul_one,Real.rpow_sub (by positivity)] at hn
  have h1 := (le_div_iff₀ (by positivity)).mp hn
  have h2 := (inv_mul_le_iff₀ hc).mp h1
  unfold target
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n.sqrt)).trans
  exact le_of_eq (by ring)

theorem target_ne_zero (ε : ℝ) : ∃ᶠ n in atTop, target ε n ≠ 0 := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have := Nat.sqrt_pos.mpr hn
  have := H_pos n
  unfold target
  positivity

/-- For each positive exponent, obtain a rational strictly smaller exponent 1/(2j). -/
theorem choose_stage (he : 0 < ε) : ∃ j : ℕ, 3 ≤ j ∧ (1:ℝ)/(2*j) < ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  refine ⟨j+3,by omega,?_⟩
  have h1 := (div_lt_iff₀ he).mp hj
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- A separate family of measured implementations is sufficient for the fixed-ε assertion. -/
theorem fixed_rate {times : ℕ → ℕ → ℕ}
    (stages : ∀ j : ℕ, 3 ≤ j → ∃ k K, Audited b k K (fun _ => 1) (fun _ => 2*j) (times j))
    (he : 0 < ε) :
    ∃ j, 3 ≤ j ∧ (fun n => (times j n:ℝ)) =O[atTop] goalRate ε := by
  obtain ⟨j,hj,hsmall⟩ := choose_stage he
  obtain ⟨k,K,h⟩ := stages j hj
  refine ⟨j,hj,(epsilon_bound h hsmall ?_).trans (rate_compare he.le)⟩
  exact Eventually.of_forall (fun _ => by simp)

/-- Budgeted simulation: spent j counts all bit steps up through completion of stage j.
This finite maximum describes the result of stopping at the first incomplete stage. -/
def registered (spent : ℕ → ℕ) (n : ℕ) :=
  (range (ell n+1)).filter (fun j => 3 ≤ j ∧ spent j ≤ ell n)

def stage (spent : ℕ → ℕ) (n : ℕ) := (registered spent n).sup id

theorem stage_to_top (spent : ℕ → ℕ) : Tendsto (stage spent) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (k+3)),
    ell_to_top.eventually (eventually_ge_atTop (spent (k+3)))] with n hn hc
  have h : k+3 ∈ registered spent n := mem_filter.mpr
    ⟨mem_range.mpr (by omega), by omega,hc⟩
  exact (Nat.le_add_right k 3).trans (Finset.le_sup (f:=id) h)

theorem completed (spent : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ stage spent n ∧ stage spent n ≤ ell n ∧ spent (stage spent n) ≤ ell n := by
  filter_upwards [(stage_to_top spent).eventually (eventually_ge_atTop 3)] with n hn
  have hs : (registered spent n).Nonempty := by
    by_contra! he
    simp [stage,he] at hn
  obtain ⟨j,hj,h⟩ := exists_mem_eq_sup _ hs id
  have he : stage spent n = j := h
  obtain ⟨hj1,hj2,hj3⟩ := mem_filter.mp hj
  rw [mem_range] at hj1
  rw [he]
  exact ⟨hj2,by omega,hj3⟩

def den (spent : ℕ → ℕ) (n : ℕ) := 2*stage spent n

theorem den_to_top (spent : ℕ → ℕ) : Tendsto (den spent) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (stage_to_top spent)

theorem uniform_rate {spent : ℕ → ℕ} (h : Audited b k K (fun _ => 1) (den spent) t)
    (he : 0 < ε) : (fun n => (t n:ℝ)) =O[atTop] target ε := by
  obtain ⟨j,hj,hj'⟩ := choose_stage he
  apply epsilon_bound h hj'
  filter_upwards [(den_to_top spent).eventually (eventually_ge_atTop (2*j))] with n hn
  have h1 : 0 < j := by omega
  have h2 : (2:ℝ)*j ≤ den spent n := by exact_mod_cast hn
  rw [Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity) h2

theorem uniform_strict {spent : ℕ → ℕ} (h : Audited b k K (fun _ => 1) (den spent) t)
    (he : 0 < ε) : (fun n => (t n:ℝ)) =o[atTop] goalRate ε :=
  ((uniform_rate h (half_pos he)).trans_isLittleO
    (gap_little (half_lt_self he))).trans_isBigO (rate_compare he.le)

theorem excludes_fixed_log {spent : ℕ → ℕ} (h : Audited b k K (fun _ => 1) (den spent) t)
    (he : 0 < ε) : ¬ goalRate ε =O[atTop] (fun n => (t n:ℝ)) := by
  intro hlow
  have ha := ((rate_compare he.le).trans hlow).trans (uniform_rate h (half_pos he))
  exact (gap_little (half_lt_self he)).not_isBigO (target_ne_zero _) ha

end BSV2.Cost

