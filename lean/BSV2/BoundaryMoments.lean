import BSV2.BoundaryDivisors

/-!
Global moment bounds with the same interval, cutoffs, and exponent as in the manuscript.

The weighted fourth moment is proved by iterating the elementary convolution bound
tau(x)^(j+1) ≤ ∑ d ∣ x, tau(d)^j * tau(x/d)^j.
This avoids introducing a separate function that counts sixteen-factor decompositions.
-/

namespace BSV2.Boundary
open Finset

variable {n m W H ell d v : ℕ}

noncomputable def tauWeight (j x : ℕ) : ℝ := (tau x : ℝ)^j / x

theorem tauWeight_nonneg (j x : ℕ) : 0 ≤ tauWeight j x := by
  unfold tauWeight
  positivity

theorem sum_quotient_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (m d : ℕ) : ∑ x ∈ Icc 1 m with d ∣ x, f (x/d) ≤ ∑ i ∈ Icc 1 m, f i := by
  let S := (Icc 1 m).filter (d ∣ ·)
  have hd : ∀ x ∈ S, d ∣ x := fun _ h => (mem_filter.mp h).2
  have hu : S.image (· / d) ⊆ Icc 1 m := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hx1,hxm⟩ := mem_Icc.mp (mem_filter.mp hx).1
    have hd' := Nat.pos_of_dvd_of_pos (hd x hx) hx1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx1 (hd x hx)) hd',
       (Nat.div_le_self x _).trans hxm⟩
  have hi : Set.InjOn (fun i => i/d) ↑S := by
    intro x hx y hy he
    have hv := congrArg (fun i => i*d) he
    simpa only [Nat.div_mul_cancel (hd x hx), Nat.div_mul_cancel (hd y hy)] using hv
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hf i)

private theorem tauWeight_step (j x : ℕ) :
    tauWeight (j+1) x ≤ ∑ d ∈ x.divisors, tauWeight j d * tauWeight j (x/d) := by
  have he : tauWeight (j+1) x = ∑ _d ∈ x.divisors, (tau x:ℝ)^j / x := by
    rw [sum_const, nsmul_eq_mul]
    unfold tauWeight tau
    rw [pow_succ]
    ring
  rw [he]
  refine sum_le_sum fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors hd
  have h : (tau x:ℝ) ≤ (tau d:ℝ)*tau (x/d) := by
    have hh := tau_submultiplicative d (x/d)
    rw [Nat.mul_div_cancel' hdiv] at hh
    exact_mod_cast hh
  have hx : (d:ℝ)*↑(x/d) = (x:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdiv
  calc
    _ ≤ ((tau d:ℝ)*tau (x/d))^j / x :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h j) (by positivity)
    _ = _ := by unfold tauWeight; rw [div_mul_div_comm, hx, mul_pow]

theorem tauWeight_square (m j : ℕ) :
    ∑ x ∈ Icc 1 m, tauWeight (j+1) x ≤ (∑ x ∈ Icc 1 m, tauWeight j x)^2 := by
  calc
    _ ≤ ∑ x ∈ Icc 1 m, ∑ d ∈ Icc 1 m with d ∣ x, tauWeight j d * tauWeight j (x/d) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hx
      have hsmall : small m x = x.divisors :=
        filter_eq_self.mpr fun _ hd => (Nat.divisor_le hd).trans hu
      rw [← small_eq m hl, hsmall]
      exact tauWeight_step j x
    _ = ∑ d ∈ Icc 1 m, ∑ x ∈ Icc 1 m with d ∣ x, tauWeight j d * tauWeight j (x/d) := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ d ∈ Icc 1 m, tauWeight j d * ∑ x ∈ Icc 1 m, tauWeight j x := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_quotient_le (tauWeight j) (tauWeight_nonneg j) m d) (tauWeight_nonneg _ _)
    _ = _ := by rw [← sum_mul, sq]

theorem weighted_tau_le (hm : m < 2^H) (j : ℕ) :
    (∑ x ∈ Icc 1 m, tauWeight j x) ≤ (H:ℝ)^(2^j : ℕ) := by
  induction j with
  | zero =>
    simpa [tauWeight, harmonic] using harmonic_le_of_lt_pow hm
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (tauWeight_square m j).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => tauWeight_nonneg _ _) ih _)

/-- Double-count the true small divisors by their multiplicities in the union. -/
theorem sum_small_eq (f : ℕ → ℝ) (n m W : ℕ) :
    (∑ v ∈ V n m W, ∑ d ∈ small m v, f d) =
        ∑ d ∈ Icc 1 m, (counts n m W d : ℝ) * f d := by
  calc
    _ = ∑ v ∈ V n m W, ∑ d ∈ Icc 1 m with d ∣ v, f d := by
      exact sum_congr rfl fun v hv => by rw [small_eq _ (v_pos hv)]
    _ = ∑ d ∈ Icc 1 m, ∑ v ∈ V n m W with d ∣ v, f d := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by simp [counts, nsmul_eq_mul]

theorem sum_small_pow_le (n : ℕ) (hm : m < 2^H) (hw : m ≤ W) (j : ℕ) :
    (∑ v ∈ V n m W, ∑ d ∈ small m v, (tau d:ℝ)^j) ≤
      3*(W:ℝ)*(H:ℝ)^(2^j:ℕ) := by
  rw [sum_small_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_tau_le hm j)
      (show 0 ≤ 3*(W:ℝ) by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact (mul_le_mul_of_nonneg_right (counts_cast_le n hw hl hu) (by positivity :
    0 ≤ (tau d:ℝ)^j)).trans (by unfold tauWeight; exact le_of_eq (by ring))

theorem tau_sum_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (hw : m ≤ W) :
    (∑ v ∈ V n m W, tau v) ≤ 6*W*H := by
  have h1 := sum_small_pow_le n (power_height hH) hw 0
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, pow_one] at h1
  have h2 : (∑ v ∈ V n m W, (small m v).card) ≤ 3*W*H := by exact_mod_cast h1
  calc
    _ ≤ ∑ v ∈ V n m W, 2 * (small m v).card :=
      sum_le_sum fun _ hv => small_half (v_below_square hm hv)
    _ ≤ _ := by
      rw [← mul_sum, show 6*W*H = 2*(3*W*H) by ring]
      exact Nat.mul_le_mul_left 2 h2

theorem tau_moment_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1) (hw : m ≤ W) :
    (∑ v ∈ V n m W, (tau v:ℝ)^((13:ℝ)/5)) ≤ 96*(W:ℝ)*(H:ℝ)^16 := by
  have h1 := sum_small_pow_le n (power_height hH) hw 4
  norm_num only at h1
  calc
    _ ≤ ∑ v ∈ V n m W, 32*(∑ d ∈ small m v, (tau d:ℝ)^4) :=
      sum_le_sum fun _ hv => small_moment (v_below_square hm hv)
    _ ≤ _ := by rw [← mul_sum]; linarith

end BSV2.Boundary
