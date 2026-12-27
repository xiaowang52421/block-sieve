import BSV2.RAMDenseBands

/-! Include the two staging copies, initialization and loop overhead in a
single finite inequality for the dense strategy. -/
namespace BSV2.RAM.Main.Job.Dense
open Wave Boundary Cost Planes Appendix.Gen.Emit Filter Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b n S G U N k B : ℕ} {α : ℝ}
noncomputable section

def coeff (B : ℕ) := 20+5*B

def invoice (F : Provider b) (n S U N k G : ℕ) :=
  (S/H n^1+k*N*U)+(Slice.wholeBudget F n S U N 4 1 k G + k*N*U)

theorem total (F : Provider b) (hs : H n ≤ S) (hg : G ≤ 2*H n)
    (hu : F.alpha n ≤ 1) (hc : (H n+3)*k*N*U ≤ B*S) :
    (((H n+3)*(invoice F n S U N k G + 1):ℕ):ℝ) ≤
      (coeff B:ℝ)*S*weight n (F.alpha n) := by
  let C := denseCap U (ell n) 102 (F.alpha n) N G
  have e : (H n+3)*(invoice F n S U N k G+1) =
      ((H n+3)*(2*(S/H n)+3) + 2*((H n+3)*k*N*U)) + (H n+3)*(k*C) := by
    unfold invoice Slice.wholeBudget C
    rw [pow_one]
    ring
  have h₀ : (H n+3)*(2*(S/H n)+3) + 2*((H n+3)*k*N*U) ≤ (20+2*B)*S := by
    rw [Nat.add_mul 20 (2*B) S,Nat.mul_assoc 2 B]
    exact Nat.add_le_add (start hs) (Nat.mul_le_mul_left _ hc)
  have h₁ : (((H n+3)*(2*(S/H n)+3) + 2*((H n+3)*k*N*U):ℕ):ℝ) ≤
      (((20+2*B)*S:ℕ):ℝ)*weight n (F.alpha n) :=
    (Nat.cast_le.mpr h₀).trans (le_mul_of_one_le_right (by positivity) (one_weight _ (F.nonneg n)))
  rw [e,Nat.cast_add]
  refine (add_le_add h₁ (bands hg (F.nonneg n) hu hc)).trans_eq ?_
  unfold coeff
  push_cast
  ring

end

end BSV2.RAM.Main.Job.Dense
