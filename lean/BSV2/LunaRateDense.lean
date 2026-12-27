import BSV2.LunaRateBounds
import BSV2.RAMWarmDense

/-! Bounds for the actual full-grid pass and its physical sweep. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b h k D : ℕ} [Fact p.Prime]
variable {z : WideJob p d b}
noncomputable section

theorem sweep_extent (z : WideJob p d b) :
    SparseCount.sweep (points z) (rankAt z) z.val.P.r (p^(d+1)) (H z.val.n) =
      3*extent z := by
  change chunks z.val.P.r (1 * Boundary.lanes (p^(d+1)) (H z.val.n)) *
      (3*(points z*rankAt z)) = 3*(z.val.packs*(points z*rankAt z))
  rw [one_mul]
  change z.val.packs * (3*(points z*rankAt z)) = _
  ring

theorem sweep_extent_rate (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) (hh : h ≤ H z.val.n) :
    (3:ℝ)*(extent z : ℝ)*(H z.val.n : ℝ) ≤
      (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h := by
  have ht := sweep_le (rate_bounds F z he ha) hh D (points z)
  rw [sweep_extent] at ht
  push_cast at ht
  exact ht

theorem fullCost_rate (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) (hh : h ≤ H z.val.n)
    (hd : h^2 ≤ H z.val.n ∨ (divisor D (ell z.val.n) ≤ h ∧
      axes z ≤ 2^root (axes z) (ell z.val.n) (b0 h D (ell z.val.n)))) :
    (fullCost F k z : ℝ) ≤ 2*((z.val.cold k : ℝ)+1) +
      ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
          (H z.val.n : ℝ) := by
  let C := denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n) (points z) (axes z)
  let B := (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
    SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h
  have h₁ : (3:ℝ)*(extent z : ℝ)*(H z.val.n : ℝ) ≤ B := sweep_extent_rate F he ha hh
  have h₂ : (3:ℝ)*(z.val.packs : ℝ)*C*(H z.val.n : ℝ) ≤ B := by
    have ht := densePacked_le (rate_bounds F z he ha) hh hd (points z)
    have hp : SparseCount.densePacked
        (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) (points z) (axes z)
          z.val.P.r (p^(d+1)) (H z.val.n) = 3*(z.val.packs*C) := by
      change chunks z.val.P.r (1*Boundary.lanes (p^(d+1)) (H z.val.n)) * (3*C) = _
      rw [one_mul]
      change z.val.packs * (3*C) = _
      ring
    rw [hp] at ht
    push_cast at ht
    dsimp only [B]
    linarith only [ht]
  have heq : fullCost F k z = 2*(z.val.cold k+1) + 2*extent z + z.val.packs*C := by
    unfold fullCost price Slice.wholeBudget
    rw [← extent_eq z]
    change (z.val.cold k+extent z)+(2+(z.val.cold k+z.val.packs*C)+extent z) = _
    ring
  have hcost : (((2*extent z + z.val.packs*C : ℕ) : ℝ))*(H z.val.n : ℝ) ≤ B := by
    push_cast
    nlinarith only [h₁,h₂]
  have hcost' := (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).mpr hcost
  rw [heq]
  push_cast
  dsimp only [B] at hcost'
  push_cast at hcost'
  linarith only [hcost']

end
end BSV2.RAM.Main.Job.WideJob
