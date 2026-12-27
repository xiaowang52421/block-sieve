import BSV2.RAMDenseCorrect
import BSV2.AppendixUniformSearch
import BSV2.AppendixEngineExists
import BSV2.AppendixBankProgram

/-! Unconditional dense reference programs. The standard driver gives exponent
one half and the effective, shared construction gives one third. Neither uses a
sparse scheduling premise. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

open Appendix.Gen

theorem half (hb : 2≤b) : Achieved b (1/2) := by
  let : NeZero b := ⟨by omega⟩
  have q : Achieved b (1/((2:ℕ):ℝ)) := by
    apply fixed hb (m:=2) (by decide)
    intro i
    let : NeZero i.modulus := ⟨(Nat.pow_pos i.prime.pos).ne'⟩
    refine component i (Provider.classical_valid i.modulus) (by decide) ?_
    exact Eventually.of_forall fun n => by norm_num [Provider.alpha,Provider.classical]
  simpa using q

theorem adaptive_power {A : Machines b} (D : Suite A) (M : ∀ i, Bank.Component A i)
    (i : Part b) :
    ∀ᶠ n in atTop, (Provider.adaptive D M i).alpha n ≤ 1 ∧
      (Provider.adaptive D M i).alpha n ≤ 2*(1/((3:ℕ):ℝ)) := by
  filter_upwards [(den_to_top D.registry.spent).eventually (eventually_ge_atTop 12)] with n h
  have hi : (12:ℝ)≤den D.registry.spent n := by exact_mod_cast h
  have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<12) hi
  change 1/2+2*(1/(den D.registry.spent n:ℝ)) ≤ (1:ℝ) ∧
    1/2+2*(1/(den D.registry.spent n:ℝ)) ≤ 2*(1/((3:ℕ):ℝ))
  push_cast
  constructor <;> linarith

theorem third (hb : 2≤b) : Achieved b (1/3) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  have q : Achieved b (1/((3:ℕ):ℝ)) :=
    fixed hb (m:=3) (by decide) fun i =>
      component i (Provider.adaptive_valid D M i) (by decide) (adaptive_power D M i)
  simpa using q

end

end BSV2.RAM.Main.Job.Dense
