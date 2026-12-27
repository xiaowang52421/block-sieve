import BSV2.RAMFromShears
import BSV2.LunaRateReciprocal

/-! The transfer theorem for arbitrary uniform generators. At equality the integer selector realizes S = m. Strictly above equality a constant integer reciprocal suffices, without a real exponentiation instruction. -/
namespace BSV2.RAM.Main
open Job Cost Filter Asymptotics
open Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

variable {α : ℝ}

/-- A fixed integer denominator is enough for the unbalanced transfer exponent. -/
theorem fixed_transfer (hb : 2 ≤ b) (hu : UniformKernels b α)
    (hl : 1/2 < α) (hh : α ≤ 1) :
    ∃ (c k C : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      ∀ᶠ n in atTop, (T n:ℝ) ≤ (C:ℝ)*Cost.target (α-1/2) n*(ell n:ℝ)^k := by
  obtain ⟨d,hd,he,hf⟩ := reciprocal_exists (sub_pos.mpr hl) (by linarith)
  have hp : ∀ᶠ n in atTop, α ≤ Job.alpha (fun _ => d) n :=
    Eventually.of_forall fun _ => by unfold Job.alpha; linarith
  have hq : ∀ᶠ n in atTop, Job.alpha (fun _ => d) n ≤ 1 := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    exact Eventually.of_forall fun _ => by
      unfold Job.alpha
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h]
  obtain ⟨c,k,T,q,hq',C,hC⟩ := program_from_shears hb hu (by linarith)
    (fixed_den (show 0<d by omega)) hp hq
  refine ⟨c,k,C,T,q,hq',?_⟩
  filter_upwards [hC] with n hn
  have hh' : (1:ℝ) ≤ H n := by exact_mod_cast H_pos n
  exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh' he)
    (by positivity : (0:ℝ) ≤ n.sqrt)) (by positivity : (0:ℝ) ≤ C)) (by positivity))

theorem shear_transfer (hb : 2 ≤ b) (hu : UniformKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target (α-1/2) n*(ell n:ℝ)^k) := by
  have good : ∃ (c k C : ℕ) (T : ℕ → ℕ) (q : Cmd), TablesWithin b c T q ∧
      ∀ᶠ n in atTop, (T n:ℝ) ≤ (C:ℝ)*Cost.target (α-1/2) n*(ell n:ℝ)^k := by
    rcases hl.eq_or_lt with e|h
    · subst α
      simpa only [Cost.target,sub_self,Real.rpow_zero,mul_one] using unshifted_program hb hu
    exact fixed_transfer hb hu h hh
  obtain ⟨c,k,C,T,q,hq,hC⟩ := good
  refine ⟨c,k,T,q,hq,IsBigO.of_bound (C:ℝ) ?_⟩
  filter_upwards [hC] with n hn
  unfold Cost.target at *
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact hn.trans_eq (mul_assoc ..)

end BSV2.RAM.Main
