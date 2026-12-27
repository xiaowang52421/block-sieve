import BSV2.LunaRateBounds

/-! Bound a live pass, retaining the cold startup separately. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b h k D i : ℕ} [Fact p.Prime] [Fact (1 < p^(d+1))]
variable {z : WideJob p d b} {v : Request}
noncomputable section

theorem passFee_rate (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hh : h ≤ H z.val.n) (hs : H z.val.n < h^2)
    (hb : divisor D (ell z.val.n) ≤ h)
    (e : AtScale z v (b0 h D (ell z.val.n)) i)
    (hg : v.groups = groupCount z (blockCount z v (b0 h D (ell z.val.n)))) :
    (passFee F k z v : ℝ) ≤
      2*(H z.val.n : ℝ)*((z.val.cold k : ℝ)+1) +
        ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
          SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
            (H z.val.n : ℝ) := by
  have hc := rate_bounds F z he ha
  have hp := scalePacked_le (I:=(engine p d b).grid z) hc (scores z v) (centered z v) hh hs hb e.valid
  have hsc := scanBill_le_scalePacked F (Coding.evalBudget p) e hg
  have hsc' := (Nat.le_mul_of_pos_left (scanBill F z v) (by decide : 0 < 3)).trans hsc
  have hsc'' : (scanBill F z v : ℝ)*(H z.val.n : ℝ) ≤
      (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsc') (by positivity)).trans hp
  have hstartup : (samples z v : ℝ)*((z.val.cold k : ℝ)+1) ≤
      2*(H z.val.n : ℝ)*((z.val.cold k : ℝ)+1) := by
    have hsam : samples z v ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsam) (by positivity)
  have hscan := (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).mpr hsc''
  unfold passFee
  push_cast
  exact add_le_add hstartup hscan

end
end BSV2.RAM.Main.Job.WideJob



