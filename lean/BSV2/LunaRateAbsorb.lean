import BSV2.LunaRateDepth
import BSV2.WavePlan

/-! A fixed polynomial overhead times the actual clock rate fits the
coefficient of the live cost goal. -/
namespace BSV2.RAM.Main.Job.WideJob
open Cost SparseCount
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

def clockRatePower (t : ℕ) := 202+2*t

theorem clock_totalRate_le_load (z : WideJob p d b) (t : ℕ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n) :
    (ell z.val.n+1)^t * totalRate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) ≤
      Cost.load z.val.n (clockRatePower t) := by
  have h₁ : 2 ≤ ell z.val.n := by omega
  have h₂ : ell z.val.n+1 ≤ (ell z.val.n)^2 := by nlinarith
  have h₃ : (ell z.val.n+1)^t ≤ (ell z.val.n)^(2*t) := calc
    _ ≤ ((ell z.val.n)^2)^t := Nat.pow_le_pow_left h₂ _
    _ = _ := (pow_mul ..).symm
  have h₄ : totalRate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) ≤
      (ell z.val.n)^202 := by
    have hc := clockAt_power z he
    exact totalRate_le h₁ hb (by omega : 2*clockAt z ≤ (ell z.val.n)^5) 102
  calc
    _ ≤ (ell z.val.n)^(2*t) * (ell z.val.n)^202 := Nat.mul_le_mul h₃ h₄
    _ = (ell z.val.n)^(clockRatePower t) := by
      rw [← pow_add]
      unfold clockRatePower
      congr 1
      omega
    _ ≤ Cost.load z.val.n (clockRatePower t) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem clock_target_le_goal (z : WideJob p d b) (t j : ℕ) (α : ℝ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n) :
    (((ell z.val.n+1)^t * totalRate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℕ) : ℝ) *
      SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) α (deficit (points z) j) ≤
        Cost.goal z.val.design (clockRatePower t) α j := by
  have hn : (((ell z.val.n+1)^t * totalRate (p^(d+1)) (ell z.val.n) 102
      (2*clockAt z) : ℕ) : ℝ) ≤ (Cost.load z.val.n (clockRatePower t) : ℝ) := by
    exact_mod_cast clock_totalRate_le_load z t he hb
  have hr : rankAt z = z.val.design.layout.e := (rank_shift z).symm
  have hp : points z = z.val.design.layout.N := number z
  unfold SparseCount.target Cost.goal
  rw [hr,hp]
  calc
    _ ≤ (Cost.load z.val.n (clockRatePower t) : ℝ) *
        ((z.val.design.layout.e : ℝ)*z.val.design.layout.r*z.val.design.layout.N*
          profile (H z.val.n) α (deficit z.val.design.layout.N j)) :=
      mul_le_mul_of_nonneg_right hn
        (mul_nonneg (by positivity) (profile_nonneg ..))
    _ = _ := by ring

end
end BSV2.RAM.Main.Job.WideJob

