import BSV2.LunaRateAbsorb
import BSV2.LunaRateBranch
import BSV2.LunaRateDenseCold
import BSV2.LunaScaleChoiceDefs

/-! A common real unit for the cost of an actual Fourier layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

def layerUnit (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℝ :=
  ((SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ) *
    SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
      (F.alpha z.val.n) (heightJ z j)) / (H z.val.n : ℝ)

theorem layerUnit_cold (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    ((z.val.cold 4 : ℝ)+1)*(H z.val.n : ℝ) ≤ layerUnit F z j := by
  have hprof := SparseCount.profile_unit (F.nonneg z.val.n) ha
    (H_pos z.val.n) (heightJ_le z j)
  have hr : rankAt z = z.val.design.layout.e := (rank_shift z).symm
  have hn : points z = z.val.design.layout.N := number z
  have hlen : (32:ℝ)*(z.val.S:ℝ) ≤
      (rankAt z : ℝ)*z.val.P.r*(points z : ℝ) := by
    rw [hr,hn]
    exact_mod_cast z.val.design.lengthLo
  have ht : (8:ℝ)*(z.val.S:ℝ) ≤
      SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
        (F.alpha z.val.n) (heightJ z j) := by
    unfold SparseCount.target
    calc
      _ = (8*(z.val.S:ℝ))*1 := by ring
      _ ≤ (8*(z.val.S:ℝ))*(4*profile (H z.val.n) (F.alpha z.val.n) (heightJ z j)) :=
        mul_le_mul_of_nonneg_left hprof (by positivity)
      _ = (32*(z.val.S:ℝ))*profile (H z.val.n) (F.alpha z.val.n) (heightJ z j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlen (SparseCount.profile_nonneg ..)
  have hr' : (1:ℝ) ≤ SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) := by
    exact_mod_cast (show 1 ≤ SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) from
      (by decide : 1 ≤ 4).trans (SparseCount.rate_four (by omega) (Job.two p d) 102 (2*clockAt z)))
  have hbig : (8:ℝ)*z.val.S ≤
      (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
          (F.alpha z.val.n) (heightJ z j) := by
    exact ht.trans ((le_mul_of_one_le_left (SparseCount.target_nonneg ..) hr'))
  have hc : 1 ≤ z.val.cold 4 := cold_pos_of_exponent z (by omega)
  have hcs : z.val.cold 4 * (H z.val.n)^4 ≤ z.val.S := Nat.div_mul_le_self ..
  have hnat : (z.val.cold 4+1)*(H z.val.n)^2 ≤ 2*z.val.S := calc
    _ ≤ (2*z.val.cold 4)*(H z.val.n)^4 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (H_pos _) (by decide))
    _ = 2*(z.val.cold 4*(H z.val.n)^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcs
  have hreal : (((z.val.cold 4:ℝ)+1)*(H z.val.n:ℝ)^2) ≤ 2*(z.val.S:ℝ) := by
    exact_mod_cast hnat
  unfold layerUnit
  apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
  calc
    _ = ((z.val.cold 4:ℝ)+1)*(H z.val.n:ℝ)^2 := by ring
    _ ≤ 2*(z.val.S:ℝ) := hreal
    _ ≤ 8*(z.val.S:ℝ) := by have := Nat.cast_nonneg (α:=ℝ) z.val.S; linarith
    _ ≤ _ := hbig

theorem layerUnit_one (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    1 ≤ layerUnit F z j := by
  have h := layerUnit_cold F z j he ha
  have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
  have hc : (1:ℝ) ≤ (z.val.cold 4:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (z.val.cold 4); linarith
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ H z.val.n)
  linarith only [h,hh,hm]

theorem layerUnit_extent (F : Provider (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) :
    (extent z : ℝ) ≤ layerUnit F z j := by
  have h := sweep_extent_rate (D:=2*clockAt z) F he ha (heightJ_le z j)
  unfold layerUnit
  apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
  have hp : 0 ≤ (extent z:ℝ)*(H z.val.n:ℝ) := by positivity
  linarith only [h,hp]

private theorem scale_div_cancel (a b c : ℝ) (hc : c ≠ 0) : a*(b/c)*c = a*b := by
  rw [mul_assoc, div_mul_cancel₀ _ hc]

theorem layerUnit_goal (F : Provider (p^(d+1))) (z : WideJob p d b) (j t : ℕ)
    (he : 16000 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n) :
    ((ell z.val.n:ℝ)+1)^t * layerUnit F z j * (H z.val.n:ℝ) ≤
      Cost.goal z.val.design (clockRatePower t) (F.alpha z.val.n) j := by
  have hn : (H z.val.n:ℝ) ≠ 0 := by exact_mod_cast (H_pos z.val.n).ne'
  have hr : (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ) ≤
      (SparseCount.totalRate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left
      (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z))
      (show 0 < 5+(6*ell z.val.n+8)*(2*clockAt z) by omega))
  let x := ((ell z.val.n:ℝ)+1)^t
  let y := SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
    (F.alpha z.val.n) (heightJ z j)
  let a := (SparseCount.rate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ)
  let c := (SparseCount.totalRate (p^(d+1)) (ell z.val.n) 102 (2*clockAt z) : ℝ)
  have hy : 0 ≤ y := SparseCount.target_nonneg ..
  have hx : 0 ≤ x := by dsimp [x]; positivity
  calc
    _ = x*(a*y) := scale_div_cancel x (a*y) _ hn
    _ ≤ x*(c*y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hy) hx
    _ ≤ _ := by
      have ht := clock_target_le_goal z t j (F.alpha z.val.n) he hb
      push_cast at ht
      simpa only [x,y,c,heightJ,mul_assoc] using ht
end
end BSV2.RAM.Main.Job.WideJob





