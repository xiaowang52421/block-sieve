import BSV2.RAMNearPower

/-! The component budgets already account for all fixed work. Remove the two
variable visits and the repeated launch time when reusing these bounds. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

theorem free : Budgeted four 0 (fun _ => 0) :=
  (sqrt_budget four).mono (Eventually.of_forall fun _ => Nat.zero_le _)

theorem Fits.visits (q : Fits t) (p d : ℕ) : Fits (Job.visits p d t) := by
  obtain ⟨_,v⟩ := visits_budget free p d
  refine ((of_budget v).add (q.add q)).mono (Eventually.of_forall fun n => ?_)
  unfold Job.visits
  omega

theorem Fits.launch (q : Fits t) (j : ℕ) : Fits (fun n => Job.total j n (t n)) := by
  refine ((of_budget (Job.budget j free)).add (q.scale (2^j))).mono
    (Eventually.of_forall fun n => ?_)
  unfold Job.total
  rw [Nat.add_mul,Nat.mul_comm (t n)]
  omega

end

end BSV2.RAM.Main.Near
