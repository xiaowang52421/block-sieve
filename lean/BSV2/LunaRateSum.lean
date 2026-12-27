import BSV2.LunaRatePass
import BSV2.RAMTourRequest

/-! Sum the live pass charges over the valid scales. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount Finset
variable {p d b h k D : ℕ} [Fact p.Prime] [Fact (1 < p^(d+1))]
variable {z : WideJob p d b} {v : Request}
noncomputable section

theorem passes_rate (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hh : h ≤ H z.val.n) (hs : H z.val.n < h^2)
    (hb : divisor D (ell z.val.n) ≤ h)
    (hr : 2^root (axes z) (ell z.val.n) (b0 h D (ell z.val.n)) ≤ axes z) :
    (((∑ i ∈ validScales (axes z) (ell z.val.n) (b0 h D (ell z.val.n)),
      passFee F k z (dispatch z v (b0 h D (ell z.val.n)) i)) : ℕ) : ℝ) ≤
      (ell z.val.n : ℝ) * (2*(H z.val.n : ℝ)*((z.val.cold k : ℝ)+1) +
        ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
          SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
            (H z.val.n : ℝ)) := by
  let s := validScales (axes z) (ell z.val.n) (b0 h D (ell z.val.n))
  let B := 2*(H z.val.n : ℝ)*((z.val.cold k : ℝ)+1) +
    ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
      SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
        (H z.val.n : ℝ)
  have hB : 0 ≤ B := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by positivity) (target_nonneg ..)) (by positivity))
  have hsum : (((∑ i ∈ s, passFee F k z (dispatch z v (b0 h D (ell z.val.n)) i)) : ℕ) : ℝ) ≤
      (s.card : ℝ)*B := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ s, B := sum_le_sum fun i hi =>
        passFee_rate (k:=k) F he ha hh hs hb (dispatch_valid v hi) rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  exact hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (validScales_card (height_lt _) (axes_le z) hr)) hB)

theorem passes_total_rate (F : Provider (p^(d+1)))
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1)
    (hh : h ≤ H z.val.n) (hs : H z.val.n < h^2)
    (hb : divisor D (ell z.val.n) ≤ h)
    (hr : 2^root (axes z) (ell z.val.n) (b0 h D (ell z.val.n)) ≤ axes z) :
    ((((ell z.val.n+1)*(z.val.cold k+1) +
      ∑ i ∈ validScales (axes z) (ell z.val.n) (b0 h D (ell z.val.n)),
        passFee F k z (dispatch z v (b0 h D (ell z.val.n)) i)) : ℕ) : ℝ) ≤
      ((ell z.val.n : ℝ)+1)*((z.val.cold k : ℝ)+1) +
      (ell z.val.n : ℝ) * (2*(H z.val.n : ℝ)*((z.val.cold k : ℝ)+1) +
        ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 D : ℝ) *
          SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n) (F.alpha z.val.n) h) /
            (H z.val.n : ℝ)) := by
  have ht := passes_rate (v:=v) (k:=k) F he ha hh hs hb hr
  push_cast at ht
  push_cast
  exact add_le_add le_rfl ht

end
end BSV2.RAM.Main.Job.WideJob


