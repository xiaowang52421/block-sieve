import BSV2.LunaRateGridReachPlans
import BSV2.Growth

/-! The grid family has a fixed polynomial clock bound. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary BSV2.RAM Filter
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} {b : Family p d}
noncomputable section

theorem clockAt_power (z : WideJob p d b) (he : 2 ≤ ell z.val.n) :
    2*clockAt z+1 ≤ (ell z.val.n)^(b.D+1) := by
  have ht : 2*clockAt z ≤ (ell z.val.n)^b.D := z.val.size.steps
  have hp : 1 ≤ (ell z.val.n)^b.D := Nat.pow_pos (ell_pos _)
  calc
    _ ≤ 2*(ell z.val.n)^b.D := by omega
    _ ≤ (ell z.val.n)^b.D * ell z.val.n := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_right ((ell z.val.n)^b.D) he
    _ = _ := (pow_succ ..).symm

theorem ratePlans_length_le_limit_eventually (b : Family p d) :
    ∀ᶠ n : ℕ in atTop, ∀ z : WideJob p d b, z.val.n = n →
      (ratePlans z).length ≤ RAM.limit n := by
  filter_upwards [ell_absorb_nat 1 b.D] with n hn
  intro z hz
  subst n
  calc
    _ = 2*clockAt z := ratePlans_length z
    _ ≤ (ell z.val.n)^b.D := z.val.size.steps
    _ ≤ H z.val.n := by simpa only [one_mul] using hn
    _ ≤ _ := Gen.limit_height _

end
end BSV2.RAM.GridRun.Job.WideJob

