import BSV2.LunaRateGridSparse

/-! A common real unit for the live grid layer. The actual payload is
N times the number of copies. The rate supplies the needed constant. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen SparseCount
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
noncomputable section

def layerUnit (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ) : ℝ :=
  ((SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) : ℝ) *
    SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
      (F.alpha z.val.n) (heightJ z j)) / (H z.val.n : ℝ)

omit [Fact p.Prime] in
theorem cold_pos_of_exponent (z : WideJob p d b) {k : ℕ} (hk : k ≤ ell z.val.n) :
    1 ≤ z.val.cold k := by
  have he : ell z.val.n*k ≤ (ell z.val.n)^8 :=
    (Nat.mul_le_mul_left _ hk).trans (by
      simpa only [pow_two] using (Nat.pow_le_pow_right (ell_pos z.val.n) (by decide : 2 ≤ 8)))
  have hp : H z.val.n^k ≤ Supply.padding z.val.n := by
    unfold Supply.padding
    calc
      _ ≤ (2^ell z.val.n)^k := Nat.pow_le_pow_left (height_lt _).le _
      _ = 2^(ell z.val.n*k) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have hs : Supply.padding z.val.n ≤ z.val.S :=
    z.val.size.many.trans (Nat.le_mul_of_pos_left _ z.property)
  change 1 ≤ z.val.S / (H z.val.n)^k
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos _))).mpr
  simpa only [one_mul] using hp.trans hs

theorem layerUnit_cold (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) :
    ((z.val.cold 4 : ℝ)+1)*(H z.val.n : ℝ) ≤ layerUnit F z j := by
  have hprof := SparseCount.profile_unit (F.nonneg z.val.n) F.upper
    (H_pos z.val.n) (heightJ_le z j)
  have hlen : (z.val.S:ℝ) ≤ (rankAt z:ℝ)*z.val.P.r*(points z:ℝ) := by
    have hu : 1 ≤ rankAt z := z.val.rank_pos
    have ht : z.val.P.N*z.val.P.r ≤ rankAt z*z.val.P.r*points z := by
      change z.val.P.N*z.val.P.r ≤ rankAt z*z.val.P.r*z.val.P.N
      calc
        _ = 1*z.val.P.r*z.val.P.N := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
    exact_mod_cast ht
  have ht : (z.val.S:ℝ) ≤ 4*SparseCount.target (rankAt z) z.val.P.r (points z)
      (H z.val.n) (F.alpha z.val.n) (heightJ z j) := by
    unfold SparseCount.target
    calc
      _ ≤ (rankAt z:ℝ)*z.val.P.r*(points z:ℝ) := hlen
      _ ≤ ((rankAt z:ℝ)*z.val.P.r*(points z:ℝ)) *
          (4*profile (H z.val.n) (F.alpha z.val.n) (heightJ z j)) :=
        le_mul_of_one_le_right (by positivity) hprof
      _ = _ := by ring
  have hr : (8:ℝ) ≤ SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) := by
    have hb := Boundary.slot_pos (Job.two p d)
    have hh := SparseCount.rate_lower (by omega : 1 ≤ ell z.val.n)
      (p^(d+1)) (chargeExponent b) (2*clockAt z)
    exact_mod_cast (show 8 ≤ SparseCount.rate (p^(d+1)) (ell z.val.n)
      (chargeExponent b) (2*clockAt z) by omega)
  have hbig : 2*(z.val.S:ℝ) ≤
      (SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z):ℝ) *
        SparseCount.target (rankAt z) z.val.P.r (points z) (H z.val.n)
          (F.alpha z.val.n) (heightJ z j) := by
    have hn : 0 ≤ SparseCount.target (rankAt z) z.val.P.r (points z)
        (H z.val.n) (F.alpha z.val.n) (heightJ z j) := target_nonneg ..
    have hm := mul_le_mul_of_nonneg_right hr hn
    linarith only [ht,hm]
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
    _ ≤ _ := hreal.trans hbig

theorem layerUnit_one (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) : 1 ≤ layerUnit F z j := by
  have h := layerUnit_cold F z j he
  have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
  have hc : (1:ℝ) ≤ (z.val.cold 4:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (z.val.cold 4); linarith
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ H z.val.n)
  linarith only [h,hh,hm]

omit [Fact p.Prime] in
theorem sweep_extent (z : WideJob p d b) :
    SparseCount.sweep (points z) (rankAt z) z.val.P.r (p^(d+1)) (H z.val.n) =
      3*z.val.layerSize := by
  change chunks z.val.P.r (1*Boundary.lanes (p^(d+1)) (H z.val.n)) *
      (3*(points z*rankAt z)) = 3*(z.val.packs*(points z*rankAt z))
  rw [one_mul]
  change z.val.packs*(3*(points z*rankAt z)) = _
  ring

theorem layerUnit_extent (F : Kernel (p^(d+1))) (z : WideJob p d b) (j : ℕ)
    (he : 16000 ≤ ell z.val.n) : (z.val.layerSize:ℝ) ≤ layerUnit F z j := by
  have ht := sweep_le (rate_bounds F z he) (heightJ_le z j) (2*clockAt z) (points z)
  rw [sweep_extent] at ht
  push_cast at ht
  unfold layerUnit
  apply (le_div_iff₀ (by exact_mod_cast H_pos z.val.n)).2
  have hp : 0 ≤ (z.val.layerSize:ℝ)*(H z.val.n:ℝ) := by positivity
  linarith only [ht,hp]

/- A fixed power of the logarithmic level pays for the physical layer unit.
The exponent and modulus bound are independent of the resolution. -/
omit [Fact p.Prime] in
theorem layerUnit_bound (F : Kernel (p^(d+1))) (z : WideJob p d b) (j k : ℕ)
    (he : 2 ≤ ell z.val.n) (hb : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n)
    (hk : SparseCount.exponent (chargeExponent b) b.D ≤ k) :
    layerUnit F z j ≤
      ((ell z.val.n:ℝ)^k * SparseCount.target (rankAt z) z.val.P.r (points z)
        (H z.val.n) (F.alpha z.val.n) (heightJ z j)) / (H z.val.n:ℝ) := by
  have hr : SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) ≤
      (ell z.val.n)^k := by
    have h₁ : SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) ≤
        SparseCount.totalRate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 5+(6*ell z.val.n+8)*(2*clockAt z))
    exact (h₁.trans (totalRate_le he hb z.val.size.steps (chargeExponent b))).trans
      (Nat.pow_le_pow_right (by omega) hk)
  unfold layerUnit
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hr' : (SparseCount.rate (p^(d+1)) (ell z.val.n) (chargeExponent b) (2*clockAt z):ℝ) ≤
      (ell z.val.n:ℝ)^k := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_right hr' (target_nonneg ..)

end
end BSV2.RAM.GridRun.Job.WideJob


