import BSV2.RAMWarmArgs
import BSV2.SparseCountRates

/-! The live clock has a fixed polynomial depth. -/
namespace BSV2.RAM.Main.Job.WideJob
open Gen SparseCount Cost
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem clockAt_power (z : WideJob p d b) (he : 16000 ≤ ell z.val.n) :
    2*clockAt z + 1 ≤ (ell z.val.n)^5 := by
  have h₁ : 1 ≤ (ell z.val.n)^3 := Nat.pow_pos (ell_pos _)
  have h₂ : tickCount z.val.n ≤ 5000*(ell z.val.n)^3 := by
    unfold tickCount
    omega
  have h₃ : 2*clockAt z + 1 ≤ (2:ℕ)^21 * (ell z.val.n)^3 := calc
    _ = 372*tickCount z.val.n+1 := by unfold clockAt; ring
    _ ≤ 372*(5000*(ell z.val.n)^3) + (ell z.val.n)^3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₂) h₁
    _ = (372*5000+1)*(ell z.val.n)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have h₄ : (2:ℕ)^21 ≤ (ell z.val.n)^2 :=
    (by decide : (2:ℕ)^21 ≤ 16000^2).trans (Nat.pow_le_pow_left he 2)
  calc
    _ ≤ 2^21 * (ell z.val.n)^3 := h₃
    _ ≤ (ell z.val.n)^2 * (ell z.val.n)^3 := Nat.mul_le_mul_right _ h₄
    _ = _ := by rw [← pow_add]

end
end BSV2.RAM.Main.Job.WideJob
