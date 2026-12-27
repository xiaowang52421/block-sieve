import BSV2.RAMBootstrap

/-! Conversion of a proved instruction bound to the asymptotic
conventions of the article. This module first applies it to the
preprocessor. It is independent of the older component counters. -/
namespace BSV2.RAM
open Cost Filter Asymptotics

noncomputable def rateScale (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n.sqrt:ℝ)*(H n:ℝ)^(1/(a n:ℝ))

def Budgeted (a : ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) :=
  ∃ C : ℕ, ∀ᶠ n in atTop, (t n:ℝ) ≤ (C:ℝ)*rateScale a n*(ell n:ℝ)^k

variable {a t u : ℕ → ℕ} {k l : ℕ} {ε : ℝ}

theorem rate_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ rateScale a n := by
  unfold rateScale
  positivity

theorem Budgeted.mono (h : Budgeted a k t) (ht : ∀ᶠ n in atTop, u n ≤ t n) :
    Budgeted a k u := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [ht,hC] with n hn hc
  exact (Nat.cast_le.mpr hn).trans hc

theorem Budgeted.raise (h : Budgeted a k t) (hl : k ≤ l) : Budgeted a l t := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ell_power n hl)
    (mul_nonneg (Nat.cast_nonneg _) (rate_nonneg ..)))

theorem Budgeted.add (h : Budgeted a k t) (h' : Budgeted a l u) :
    Budgeted a (max k l) (fun n => t n+u n) := by
  obtain ⟨C,hC⟩ := h.raise (le_max_left k l)
  obtain ⟨D,hD⟩ := h'.raise (le_max_right k l)
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n hc hd
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add hc hd

theorem Budgeted.window (ha : ∀ᶠ n in atTop, 0 < a n) (C : ℕ)
    (ht : ∀ᶠ n in atTop, t n ≤ C*width n (resolution a n)*ell n^k) :
    Budgeted a k t := by
  refine ⟨C*36,?_⟩
  filter_upwards [resolution_eventually,ha,ht] with n hr hp hn
  have hw : (width n (resolution a n):ℝ) ≤ 36*rateScale a n := by
    have e := (balance_finite (hr 1 (a n) hp hp) hp hp
      (show (1:ℝ)/(a n:ℝ) = ((1:ℕ):ℝ)/(a n:ℝ) by simp)).2
    exact e.trans_eq (by unfold rateScale; ring)
  refine (Nat.cast_le (α:=ℝ) |>.mpr hn).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg C))
    (by positivity : 0 ≤ (ell n:ℝ)^k)).trans_eq (by ring)

theorem Budgeted.quarter (h : Budgeted (fun _ => 4) k t) :
    (fun n => (t n:ℝ)) =O[atTop] (fun n => target (1/4) n * (ell n:ℝ)^k) := by
  obtain ⟨C,hC⟩ := h
  apply IsBigO.of_bound (C:ℝ)
  filter_upwards [hC] with n hn
  unfold rateScale at hn
  push_cast at hn
  unfold target
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact hn.trans_eq (by ring)

theorem Budgeted.relaxed (h : Budgeted a k t) (ha : Tendsto a atTop atTop)
    (he : 0 < ε) : (fun n => (t n:ℝ)) =O[atTop] target ε := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨j,hj,he'⟩ := choose_stage (half_pos he)
  apply IsBigO.of_bound 1
  filter_upwards [hC,ha.eventually (eventually_ge_atTop (2*j)),
    ell_absorb (half_pos he) C k] with n hn hu hl
  have hj' : (0:ℝ) < 2*j := by
    have : 0 < j := by omega
    positivity
  have hb := (one_div_le_one_div_of_le hj' (show 2*(j:ℝ) ≤ a n by exact_mod_cast hu)).trans he'.le
  have hx := Real.rpow_le_rpow_of_exponent_le (one_height n) hb
  unfold target
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
  have hh : 0 < (H n:ℝ) := by exact_mod_cast H_pos n
  apply hn.trans
  calc
    _ = (n.sqrt:ℝ)*((H n:ℝ)^(1/(a n:ℝ))*(C*(ell n:ℝ)^k)) := by unfold rateScale; ring
    _ ≤ (n.sqrt:ℝ)*((H n:ℝ)^(ε/2)*(H n:ℝ)^(ε/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hx hl (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hh,add_halves]

theorem Budgeted.subpower (h : Budgeted a k t) (ha : Tendsto a atTop atTop)
    (he : 0 < ε) : (fun n => (t n:ℝ)) =o[atTop] goalRate ε :=
  ((h.relaxed ha (half_pos he)).trans_isLittleO (gap_little (half_lt_self he))).trans_isBigO
    (rate_compare he.le)

end BSV2.RAM
