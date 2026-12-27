import BSV2.LunaRateInputSBudget
import BSV2.RAMMainFront

/-! The initialization, row ports and transfer into the main command are paid for uniformly over all legal resolutions. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

theorem launch_budget (j : ℕ) (h : Budget α k T) :
    Budget α k (fun n S => Main.Job.total j n (T n S)) := by
  have u : Budget α 0 (fun n _ => RowMem.loadTime n) := by
    apply Budget.linear α 50
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro S _
    have := height_le hn
    have := ell_le_height n
    unfold RowMem.loadTime
    omega
  have z : Budget α 0 (fun _ _ => 1) :=
    Budget.linear α 1 (Eventually.of_forall fun _ _ _ => by omega)
  have a : Budget α 0 (fun n _ => Gen.initialTime n) :=
    Budget.linear α 4 (Eventually.of_forall fun n _ _ => by
      unfold Gen.initialTime Gen.designTime
      omega)
  have v := a.add (u.add ((h.add z).scale (2^j)))
  simpa only [Nat.max_zero,Nat.zero_max,Main.Job.total,Nat.mul_comm _ (2^j)] using v

end BSV2.RAM.AtResolution
