import BSV2.LunaReachInputSProviderAdaptive
import BSV2.LunaReachShearPrep

/-! The critical exponent uses the supplied shear at the unshifted height. -/
namespace BSV2.RAM.Main
open BSV2.Cost Filter
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ}

theorem inputS_endpoint (i : Part b) (hu : UniformKernels b (1/2)) :
    ∃ F : Provider i.modulus, F.Valid ∧ ∀ᶠ n in atTop,
      (1:ℝ)/2 ≤ F.alpha n ∧ F.alpha n ≤ 1 ∧ F.alpha n ≤ (1:ℝ)/2+2/(H n:ℝ) := by
  let : NeZero i.modulus := ⟨(Nat.pow_pos i.prime.pos).ne'⟩
  obtain ⟨U⟩ := hu i
  have hpay : ∀ᶠ n in atTop, (1:ℝ)/2 ≤ 1/2+2*(1/(H n:ℝ)) :=
    Eventually.of_forall fun _ => le_add_of_nonneg_right (by positivity)
  have hv := U.valid_of_prep H (by norm_num) (Eventually.of_forall H_pos) hpay U.prep U.prep_ok
  refine ⟨U.provider H U.prep,hv,?_⟩
  filter_upwards [height_alpha] with n hn
  change (1:ℝ)/2 ≤ 1/2+2*(1/(H n:ℝ)) ∧
    1/2+2*(1/(H n:ℝ)) ≤ 1 ∧ 1/2+2*(1/(H n:ℝ)) ≤ 1/2+2/(H n:ℝ)
  exact ⟨le_add_of_nonneg_right (by positivity),hn,by simp only [div_eq_mul_inv,one_mul,le_refl]⟩

theorem inputS_provider (i : Part b) {α : ℝ} (hu : UniformKernels b α)
    (ha : (1:ℝ)/2 ≤ α) :
    ∃ F : Provider i.modulus, F.Valid ∧ ∀ᶠ n in atTop,
      (1:ℝ)/2 ≤ F.alpha n ∧ F.alpha n ≤ 1 ∧ F.alpha n ≤ α+2/(H n:ℝ) := by
  rcases ha.eq_or_lt with he|ht
  · subst α
    exact inputS_endpoint i hu
  · exact inputS_adaptive i ht

end BSV2.RAM.Main

