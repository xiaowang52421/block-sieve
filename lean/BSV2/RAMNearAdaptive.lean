import BSV2.RAMNearComponent

/-! The adaptive bank built with balance four is suitable for every positive
slack. Use the same suite for all the prime powers. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

open Appendix.Gen

theorem suitable {A : Machines b} (D : Suite A) (M : ∀ i, Bank.Component A i)
    (i : Part b) : Suitable (Provider.adaptive D M i) := by
  intro δ hd
  obtain ⟨j,hh,hj⟩ := choose_stage (half_pos hd)
  filter_upwards [Dense.adaptive_power D M i,
    (den_to_top D.registry.spent).eventually (eventually_ge_atTop (2*j))] with n v hn
  refine ⟨v.1,?_⟩
  have hp : (0:ℝ) < 2*j := by
    have : 0<j := by omega
    positivity
  have e := one_div_le_one_div_of_le hp (show 2*(j:ℝ) ≤ den D.registry.spent n by exact_mod_cast hn)
  change 1/2+2*(1/(den D.registry.spent n:ℝ)) ≤ 1/2+δ
  linarith

theorem components [NeZero b] : ∀ i : Part b, Ready i := by
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  intro i
  let : Fact i.val.Prime := ⟨i.prime⟩
  exact one (l:=i) (schedule (p:=i.val) (d:=i.exponent) b
    (Provider.adaptive_valid D M i) (suitable D M i))

end

end BSV2.RAM.Main.Near
