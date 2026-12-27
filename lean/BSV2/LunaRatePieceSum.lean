import BSV2.LunaRatePieceGoal
import BSV2.Profile

/-! Sum arbitrary live layer counts charged to the common fee. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

theorem pieceFees_sum (F : Provider (p^(d+1))) (z : WideJob p d b)
    (a : ℕ) (counts : ℕ → ℕ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n)
    (ha : F.alpha z.val.n ≤ 1) (ha' : (1:ℝ)/2 ≤ F.alpha z.val.n)
    (hc : ∀ j ∈ Cost.loop (H z.val.n), counts j ≤ a*pieceFee F z j) :
    ((∑ j ∈ Cost.loop (H z.val.n), counts j : ℕ):ℝ) ≤
      33*((a:ℝ)*200*(Cost.load z.val.n (clockRatePower 7):ℝ))*(z.val.S:ℝ) *
        (H z.val.n:ℝ)^(F.alpha z.val.n-1/2) *
        Cost.layerGap (H z.val.n) z.val.design.layout.N * ((ell z.val.n:ℝ)+2) := by
  have hstep (j : ℕ) (hj : j ∈ Cost.loop (H z.val.n)) :
      (counts j:ℝ)*(H z.val.n:ℝ) ≤
        ((a:ℝ)*200*(Cost.load z.val.n (clockRatePower 7):ℝ)) *
          (z.val.design.layout.e:ℝ)*z.val.design.layout.r*z.val.design.layout.N *
            Cost.profile (H z.val.n) (F.alpha z.val.n) (deficit z.val.design.layout.N j) := by
    have hg := pieceFee_goal F z j 0 he hb ha
    simp only [pow_zero,one_mul,Nat.zero_add] at hg
    calc
      _ ≤ ((a*pieceFee F z j:ℕ):ℝ)*(H z.val.n:ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc j hj) (by positivity)
      _ = (a:ℝ)*((pieceFee F z j:ℝ)*(H z.val.n:ℝ)) := by push_cast; ring
      _ ≤ (a:ℝ)*(200*Cost.goal z.val.design (clockRatePower 7) (F.alpha z.val.n) j) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by unfold Cost.goal; ring
  exact Cost.layers_to_words ha' (by positivity)
    z.val.design.lengthHi counts hstep

end
end BSV2.RAM.Main.Job.WideJob
