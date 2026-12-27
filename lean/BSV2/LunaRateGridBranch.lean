import BSV2.GridRunKernel
import BSV2.SparseCountPathCost
import BSV2.Growth

/-! Branch thresholds for arbitrary visible grid programs. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost SparseCount Filter
variable {p d : ℕ} {b : Family p d}
noncomputable section

def betaJ (z : WideJob p d b) (j : ℕ) :=
  SparseCount.b0 (heightJ z j) (2*clockAt z) (ell z.val.n)

def sparseJ (z : WideJob p d b) (j : ℕ) :=
  H z.val.n < (heightJ z j)^2 ∧ 0 < betaJ z j ∧
    2^SparseCount.root (axes z) (ell z.val.n) (betaJ z j) ≤ axes z

theorem betaJ_le (z : WideJob p d b) (j : ℕ) : betaJ z j ≤ H z.val.n :=
  (Nat.div_le_self ..).trans (heightJ_le z j)

theorem ell_mul_betaJ_le (z : WideJob p d b) (j : ℕ) :
    (ell z.val.n+1)*betaJ z j ≤ H z.val.n := by
  have hd : ell z.val.n+1 ≤ divisor (2*clockAt z) (ell z.val.n) := by
    unfold divisor
    have ht : 2 ≤ 64*(2*clockAt z+1) := by omega
    have he := ell_pos z.val.n
    exact (by omega : ell z.val.n+1 ≤ 2*ell z.val.n).trans
      (Nat.mul_le_mul_right _ ht)
  exact (Nat.mul_le_mul_right _ hd).trans
    ((b0_upper ..).trans (heightJ_le z j))

theorem divisor_clock_sq_le_height (z : WideJob p d b)
    (he : (128:ℕ)^2 * (ell z.val.n)^((b.D+1)*2) ≤ H z.val.n) :
    (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n := by
  have ht : 2*clockAt z ≤ (ell z.val.n)^b.D := z.val.size.steps
  have hp : 1 ≤ (ell z.val.n)^b.D := Nat.pow_pos (ell_pos _)
  have hd : divisor (2*clockAt z) (ell z.val.n) ≤ 128*(ell z.val.n)^(b.D+1) := calc
    _ = 64*(2*clockAt z+1)*(ell z.val.n) := rfl
    _ ≤ 64*(2*(ell z.val.n)^b.D)*(ell z.val.n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ (128*(ell z.val.n)^(b.D+1))^2 := Nat.pow_le_pow_left hd _
    _ = (128:ℕ)^2 * (ell z.val.n)^((b.D+1)*2) := by rw [mul_pow, pow_mul]
    _ ≤ _ := he

theorem divisor_clock_sq_le_height_eventually (b : Family p d) :
    ∀ᶠ n : ℕ in atTop, ∀ z : WideJob p d b, z.val.n = n →
      (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n := by
  filter_upwards [ell_absorb_nat (128^2) ((b.D+1)*2)] with n hn
  intro z hz
  apply divisor_clock_sq_le_height
  simpa only [hz] using hn

theorem divisor_clock_le (z : WideJob p d b) (j : ℕ)
    (he : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hh : H z.val.n < (heightJ z j)^2) :
    divisor (2*clockAt z) (ell z.val.n) ≤ heightJ z j := by
  by_contra! hc
  have hp := Nat.pow_le_pow_left hc.le 2
  omega

end
end BSV2.RAM.GridRun.Job.WideJob
