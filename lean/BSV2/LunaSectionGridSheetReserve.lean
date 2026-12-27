import BSV2.LunaSectionGridSheetBudget

/-! The scan charge covers all columns and their coding overhead. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open SparseCount (scanWork denseCap scan extDegree)
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem sample_size [Fact p.Prime] (z : WideJob p d b) (v : Request) :
    aux z v ≤ 4*ell z.val.n ∧ ShortCost.bits (2*samples z v) ≤ 4*ell z.val.n := by
  have hs : samples z v ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  have ht := height_lt z.val.n
  have he := ell_pos z.val.n
  constructor
  · exact (Curve.rank_le ..).trans
      ((Nat.mul_le_mul_left 2 (SparseCount.extDegree_le (Fact.out : p.Prime).two_le ht hs)).trans (by omega))
  have h : 2*samples z v ≤ 2^(ell z.val.n+2) := by rw [pow_add]; omega
  have hm := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at hm
  unfold ShortCost.bits
  omega

theorem floor_power {n U N l q : ℕ} {α : ℝ} (ha : 0≤α) (hq : 35≤q) :
    N*U*(ell n)^35 ≤ denseCap U (ell n) q α N l := by
  apply Nat.le_floor
  simp only [Nat.cast_mul,Nat.cast_pow]
  have h : (ell n:ℝ)^35 ≤ (ell n:ℝ)^q :=
    pow_le_pow_right₀ (by exact_mod_cast ell_pos n) hq
  have hi : (1:ℝ) ≤ ((l:ℝ)+1)^α := Real.one_le_rpow (by simp) ha
  calc
    _ = (ell n:ℝ)^35 * U * N := by ring
    _ ≤ (ell n:ℝ)^q * U * N := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hi

theorem power_bill (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) :
    samples z v * volume z v * (ell z.val.n)^35 ≤ scanBill F z v := by
  have h : samples z v * (points z * rankAt z * (ell z.val.n)^35) ≤ sumScan F z v := by
    rw [← card_range (samples z v),← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ =>
      (floor_power (n:=z.val.n) (l:=v.width) (F.nonneg z.val.n)
        (by unfold chargeExponent; omega : 35 ≤ chargeExponent b)).trans (Nat.le_add_right ..)
  change _ ≤ v.groups*(extDegree p (samples z v)*sumScan F z v)
  rw [volume,Nat.mul_left_comm,Nat.mul_assoc v.groups,Nat.mul_assoc (samples z v)]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_left _ (SparseCount.extDegree_pos ..)))

end
end BSV2.RAM.GridRun.Job.WideJob