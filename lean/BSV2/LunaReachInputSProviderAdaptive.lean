import BSV2.RAMFromShears
import BSV2.RAMDenseBound
import BSV2.AppendixScaleFactoryAdaptive

/-! An adaptive supplier whose price eventually fits any fixed positive slack. -/
namespace BSV2.RAM.Main
open BSV2.Cost
open Filter Appendix.Gen Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {b : ℕ} {α : ℝ}

theorem inputS_adaptive (i : Part b) (ha : (1:ℝ)/2 < α) :
    ∃ F : Provider i.modulus, F.Valid ∧ ∀ᶠ n in atTop,
      (1:ℝ)/2 ≤ F.alpha n ∧ F.alpha n ≤ 1 ∧ F.alpha n ≤ α+2/(H n:ℝ) := by
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  refine ⟨Provider.adaptive D M i,Provider.adaptive_valid D M i,?_⟩
  obtain ⟨j,hj,hsmall⟩ := choose_stage (half_pos (sub_pos.mpr ha))
  filter_upwards [(den_to_top D.registry.spent).eventually (eventually_ge_atTop (2*j)),
    Job.Dense.adaptive_power D M i] with n hn hp
  have hj' : (0:ℝ) < 2*j := by
    have : 0<j := by omega
    positivity
  have hle := one_div_le_one_div_of_le hj'
    (show (2:ℝ)*j ≤ den D.registry.spent n by exact_mod_cast hn)
  have hα : (Provider.adaptive D M i).alpha n ≤ α := by
    change (1:ℝ)/2+2*(1/(den D.registry.spent n:ℝ)) ≤ α
    linarith
  refine ⟨?_,hp.1,hα.trans (le_add_of_nonneg_right (by positivity))⟩
  change (1:ℝ)/2 ≤ 1/2+2*(1/(den D.registry.spent n:ℝ))
  exact le_add_of_nonneg_right (by positivity)

end BSV2.RAM.Main


