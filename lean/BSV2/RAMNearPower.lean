import BSV2.RAMNearScale

/-! The extra exponent of the adaptive kernel tends to zero independently
of the fixed balance denominator used by the preprocessing code. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

def four (_ : ℕ) := 4

theorem absorb (h : ∀ δ : ℝ, 0<δ → ∃ C k : ℕ, ∀ᶠ n in atTop,
    (t n:ℝ) ≤ C*horizon δ n*(ell n:ℝ)^k) : Fits t := by
  intro δ hδ
  obtain ⟨C,k,hC⟩ := h (δ/2) (half_pos hδ)
  refine ⟨1,?_⟩
  filter_upwards [hC,ell_absorb (half_pos hδ) C k] with n hc he
  rw [Nat.cast_one,one_mul]
  have hp : (0:ℝ)<H n := by exact_mod_cast H_pos n
  refine hc.trans ?_
  calc
    _ = horizon (δ/2) n*(C*(ell n:ℝ)^k) := by ring
    _ ≤ horizon (δ/2) n*(H n:ℝ)^(δ/2) :=
      mul_le_mul_of_nonneg_left he (by unfold horizon Cost.target; positivity)
    _ = _ := by
      unfold horizon Cost.target
      rw [mul_assoc,← Real.rpow_add hp,add_assoc,add_halves]

theorem base_le (n : ℕ) {δ : ℝ} (hd : 0<δ) : rateScale four n ≤ horizon δ n := by
  unfold rateScale four horizon Cost.target
  push_cast
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_height n) (le_add_of_nonneg_right hd.le))
    (by positivity)

theorem of_budget (q : Budgeted four k t) : Fits t := by
  obtain ⟨C,hC⟩ := q
  refine absorb fun δ hd => ⟨C,k,?_⟩
  filter_upwards [hC] with n hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (base_le n hd) (by positivity)) (by positivity))

theorem payment {δ α : ℝ} (hr : Resolution n (resolution four n))
    (ha : α ≤ 1/2+δ) : (resolution four n:ℝ)*(H n:ℝ)^α ≤ 8*horizon δ n := by
  have h := Dense.resolution_bound (a:=four) (α:=1/2) (by norm_num [four]) hr (by norm_num [four])
  have hp : (0:ℝ)<H n := by exact_mod_cast H_pos n
  calc
    _ ≤ (resolution four n:ℝ)*(H n:ℝ)^(1/2+δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_height n) ha)
        (by positivity)
    _ = (resolution four n:ℝ)*(H n:ℝ)^(1/2:ℝ)*(H n:ℝ)^δ := by
      rw [Real.rpow_add hp,mul_assoc]
    _ ≤ 8*rateScale four n*(H n:ℝ)^δ := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      unfold horizon Cost.target rateScale four
      push_cast
      rw [Real.rpow_add hp]
      ring

end

end BSV2.RAM.Main.Near
