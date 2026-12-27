import BSV2.RAMDenseTotal

/-! Specialize the finite invoice to the actual prime powers, support mask
excluded. The mask has its own amortized linear bound. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

variable [Fact p.Prime] {a : ℕ → ℕ}

theorem finite (F : Provider (p^(d+1))) (z : Seed.Ready p n (parameter n) (resolution a n))
    (he : 2^(3*ell n^8) ≤ z.layout.N) (hu : F.alpha n ≤ 1) :
    (layerTime (WideJob.rate F 1 a) n:ℝ) ≤
      (coeff (RowMem.factor (p^(d+1))):ℝ)*resolution a n*weight n (F.alpha n) := by
  let D := z.design d
  have h₁ := D.count_le z.resolution.2.1 (D.length_ge z.smooth he)
  have h₂ := RowMem.count_bound (Job.two p d) (padded_rows D) D.lengthHi
  have h₃ : H n ≤ resolution a n :=
    (Gen.limit_height _).trans ((Gen.limit_small _).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans z.room))
  let k := chunks D.layout.r (Boundary.lanes (p^(d+1)) (H n))
  have hh : (H n+3)*k*D.layout.N*D.layout.e ≤ RowMem.factor (p^(d+1))*resolution a n := h₂
  have eq : layerTime (WideJob.rate F 1 a) n =
      (H n+3)*(invoice F n (resolution a n) D.layout.e D.layout.N k
        (Axis.count D.moduliList.length)+1) := by
    unfold layerTime WideJob.rate
    rw [sum_const,card_range,smul_eq_mul]
    rfl
  rw [eq]
  exact total F h₃ h₁ hu hh

theorem resolution_bound (ha : 0<a n) (hr : Resolution n (resolution a n))
    (hu : α ≤ 2*(1/(a n:ℝ))) :
    (resolution a n:ℝ)*(H n:ℝ)^α ≤ 8*rateScale a n := by
  have e := (balance_finite (a:=1) (b:=a n) hr ha ha
    (show (1:ℝ)/(a n:ℝ)=((1:ℕ):ℝ)/(a n:ℝ) by simp)).1
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_height n) hu)
    (Nat.cast_nonneg _)).trans (e.trans_eq (by unfold rateScale; ring))

end

end BSV2.RAM.Main.Job.Dense
