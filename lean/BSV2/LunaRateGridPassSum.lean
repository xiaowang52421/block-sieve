import BSV2.LunaRateGridPass

/-! Sum the requests actually dispatched at valid scales. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Filter Finset
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} [Fact p.Prime] {b : Family p d} {z : WideJob p d b}
noncomputable section

theorem passes_layerUnit (F : Kernel (p^(d+1))) (v : Request) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : sparseJ z j) :
    (((∑ i ∈ validScales (axes z) (ell z.val.n) (betaJ z j),
      passFee F 4 z (dispatch z v (betaJ z j) i)) : ℕ) : ℝ) ≤
      3*(ell z.val.n:ℝ)*layerUnit F z j := by
  let s := validScales (axes z) (ell z.val.n) (betaJ z j)
  have hu : 0 ≤ 3*layerUnit F z j := by
    have h := layerUnit_one F z j z.val.size.large
    linarith
  have ht : (((∑ i ∈ s, passFee F 4 z (dispatch z v (betaJ z j) i)) : ℕ) : ℝ) ≤
      (s.card : ℝ)*(3*layerUnit F z j) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ s, (3*layerUnit F z j) := sum_le_sum fun i hi =>
        passFee_layerUnit F j hd hs (dispatch_valid v hi) rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (s.card : ℝ)*(3*layerUnit F z j) := ht
    _ ≤ (ell z.val.n : ℝ)*(3*layerUnit F z j) := by
      apply mul_le_mul_of_nonneg_right _ hu
      exact_mod_cast validScales_card (height_lt _) (axes_le z) hs.2.2
    _ = _ := by ring

theorem passes_total_layerUnit (F : Kernel (p^(d+1))) (v : Request) (j : ℕ)
    (hd : (divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n)
    (hs : sparseJ z j) :
    (((((ell z.val.n+1)*(z.val.cold 4+1)) +
      ∑ i ∈ validScales (axes z) (ell z.val.n) (betaJ z j),
        passFee F 4 z (dispatch z v (betaJ z j) i)) : ℕ) : ℝ) ≤
      4*((ell z.val.n:ℝ)+1)*layerUnit F z j := by
  have hh : (1:ℝ) ≤ H z.val.n := by exact_mod_cast H_pos z.val.n
  have hc : (z.val.cold 4:ℝ)+1 ≤ layerUnit F z j :=
    (le_mul_of_one_le_right (by positivity) hh).trans
      (layerUnit_cold F z j z.val.size.large)
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (ell z.val.n:ℝ)+1)
  have hs' := passes_layerUnit F v j hd hs
  push_cast
  have hu : 0 ≤ layerUnit F z j := (by positivity : 0 ≤ (z.val.cold 4:ℝ)+1) |>.trans hc
  push_cast at hs'
  calc
    _ ≤ ((ell z.val.n:ℝ)+1)*layerUnit F z j +
        3*(ell z.val.n:ℝ)*layerUnit F z j := add_le_add hm hs'
    _ = (4*(ell z.val.n:ℝ)+1)*layerUnit F z j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu

end
end BSV2.RAM.GridRun.Job.WideJob

