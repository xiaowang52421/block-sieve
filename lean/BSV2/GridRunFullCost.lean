import BSV2.GridRunFull
import BSV2.LunaRateGridLayer
import BSV2.LunaRateGridBranch

/-! The dense visit has the desired minimum profile whenever the hardware branch test rejects the sparse route. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)

open SparseCount
variable [Fact p.Prime]

theorem fullCost_layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : ¬ sparseJ z j) :
    (fullCost F 4 z : ℝ) ≤ 5*layerUnit F z j := by
  have he : 16000 ≤ ell z.val.n := z.val.size.large
  have hb : (heightJ z j)^2 ≤ H z.val.n ∨
      (divisor (2*clockAt z) (ell z.val.n) ≤ heightJ z j ∧
        axes z ≤ 2^root (axes z) (ell z.val.n) (betaJ z j)) := by
    by_cases hh : H z.val.n < (heightJ z j)^2
    · have hdiv := divisor_clock_le z j hd hh
      have hp : 0 < betaJ z j := b0_pos (ell_pos _) hdiv
      exact .inr ⟨hdiv, (Nat.lt_of_not_ge fun hn => hs ⟨hh,hp,hn⟩).le⟩
    exact .inl (le_of_not_gt hh)
  let C := denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n) (points z) (axes z)
  have ht : ((z.val.packs:ℝ)*C) ≤ layerUnit F z j := by
    apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
    have h := densePacked_le (rate_bounds F z he) (heightJ_le z j) hb (points z)
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    change z.val.packs*C ≤ chunks z.val.P.r (1*Boundary.lanes (p^(d+1)) (H z.val.n)) * (3*C)
    rw [one_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : (z.val.cold 4:ℝ) ≤ layerUnit F z j :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast H_pos z.val.n :
      (1:ℝ) ≤ H z.val.n)).trans (le_trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)) (layerUnit_cold F z j he))
  have hw : (extent z:ℝ) ≤ layerUnit F z j := layerUnit_extent F z j he
  change ((2*z.val.cold 4+2*extent z+z.val.packs*C:ℕ):ℝ) ≤ _
  push_cast
  linarith only [hc,hw,ht]

end WideJob
end

end BSV2.RAM.GridRun.Job
