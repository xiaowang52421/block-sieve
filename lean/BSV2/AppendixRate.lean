import BSV2.AppendixRecurrence

/-!
Convert the integer savings certificate to a uniform upper bound with
constant 2*(2*C+l^(2*A+W)). The induction is exact for every k.
-/
namespace BSV2.Appendix
open Real
variable {K : Type} [CommRing K] {l A W σ j f k C : ℕ} {α : ℝ}

noncomputable def theta (j : ℕ) : ℝ := 1/2 + 1/(2*(j:ℝ))

theorem theta_pos (j : ℕ) : 0 < theta j := by unfold theta; positivity

theorem theta_mul (hj : 1 ≤ j) : theta j*((2*j:ℕ):ℝ) = ((j+1:ℕ):ℝ) := by
  unfold theta
  push_cast
  have hj' : (0:ℝ)<j := by positivity
  field_simp

theorem Saved.real (h : Saved A W σ j) (hj : 1 ≤ j) :
    4*(σ:ℝ) ≤ (W:ℝ)*(A:ℝ)^(theta j) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : 2*j≠0)).mp
  rw [mul_pow (W:ℝ),← rpow_mul_natCast (by positivity),theta_mul hj,rpow_natCast]
  unfold Saved at h
  exact_mod_cast h

theorem Saved.shorten (h : Saved A W σ j) (hj : 1 ≤ j) (hA : 2 ≤ A)
    (ha : theta j ≤ α) (hk : reserve A W ≤ k) :
    4*(σ:ℝ)*((shorter A W k:ℝ)+1)^α ≤ (W:ℝ)*((k:ℝ)+1)^α := by
  have h1 : (1:ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have h2 : (A:ℝ)*((shorter A W k:ℝ)+1) ≤ (k:ℝ)+1 := by
    exact_mod_cast ((pieces hA hk).2.2.2.2.1.trans (Nat.le_succ k))
  have h3 := (h.real hj).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h1 ha) (Nat.cast_nonneg W))
  calc
    _ ≤ (W:ℝ)*(A:ℝ)^α*((shorter A W k:ℝ)+1)^α := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (W:ℝ)*((A:ℝ)*((shorter A W k:ℝ)+1))^α := by
      rw [mul_assoc,Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) h2 ((theta_pos j).le.trans ha)) (by positivity)

theorem induction_step {w z V U B H D x y : ℝ} (hw : 0 < w) (hz : 0 ≤ z) (hV : 0 < V)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hstep : w*V*x ≤ 2*z*U*y + w*V*(B*U))
    (hshrink : 4*z*H ≤ w*D) (ih : y ≤ 2*B*V*H) :
    x ≤ 2*B*U*D := by
  apply le_of_mul_le_mul_left _ (mul_pos hw hV)
  calc
    _ ≤ _ := hstep
    _ ≤ 2*z*U*(2*B*V*H) + w*V*(B*U)*D :=
      add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
        (le_mul_of_one_le_right (by positivity) hD)
    _ = (4*z*H)*(B*V*U) + w*V*(B*U)*D := by ring
    _ ≤ (w*D)*(B*V*U) + w*V*(B*U)*D :=
      add_le_add_left (mul_le_mul_of_nonneg_right hshrink (by positivity)) _
    _ = _ := by ring

theorem gate_bound (hl : 2 ≤ l) (hA : 2 ≤ A) (hW : 1 ≤ W)
    (hj : 1 ≤ j) (hs : Saved A W σ j) (ha : theta j ≤ α) (C k : ℕ) :
    (gateCount l A W σ C hA k:ℝ) ≤
      2*(fixedCost l A W C:ℝ)*(l:ℝ)^k*((k:ℝ)+1)^α := by
  have h0 := (theta_pos j).le.trans ha
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk1 : (1:ℝ) ≤ ((k:ℝ)+1)^α := one_le_rpow (by simp) h0
    by_cases hk : reserve A W ≤ k
    · let f := shorter A W k
      have hrec : (W:ℝ)*(l:ℝ)^f*(gateCount l A W σ C hA k:ℝ) ≤
          2*(σ:ℝ)*(l:ℝ)^k*(gateCount l A W σ C hA f:ℝ) +
          (W:ℝ)*(l:ℝ)^f*((fixedCost l A W C:ℝ)*(l:ℝ)^k) := by
        exact_mod_cast gate_recurrence hl hA hW hk σ C
      exact induction_step (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) hk1 hrec (hs.shorten hj hA ha hk) (ih f (pieces hA hk).2.1)
    · have ht : l^k ≤ fixedCost l A W C :=
        (Nat.pow_le_pow_right (by omega) (by omega : k ≤ reserve A W)).trans (Nat.le_add_left _ _)
      rw [gate_small hA (by omega),Nat.cast_mul,Nat.cast_pow]
      exact (mul_le_mul_of_nonneg_right
        ((by exact_mod_cast ht : (l:ℝ)^k ≤ fixedCost l A W C).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hk1)

variable [NeZero l]

theorem tensor_of_dft {F : Phase K l} (h : Feasible (I:=Plane l k) (dft F) C) :
    Feasible (tensor l F.root k) C :=
  ((h.input (vecEquiv l k).symm).post (vecEquiv l k)).congr (tensor_eq F)

theorem Rule.cheap {F : Phase K l} (h : Rule F A W σ)
    (hl : 2 ≤ l) (hA : 2 ≤ A) (hW : 1 ≤ W) (hj : 1 ≤ j)
    (hs : Saved A W σ j) (ha : theta j ≤ α) : Cheap l F.root α := by
  obtain ⟨C,hC⟩ := h
  exact ⟨gateCount l A W σ C hA,
    fun k => tensor_of_dft (gate_feasible hA hW hC k),
    2*(fixedCost l A W C:ℝ),by positivity,gate_bound hl hA hW hj hs ha C⟩

end BSV2.Appendix
