import BSV2.LunaSpaceGridTourExpress
import BSV2.GridRunPassFee
import BSV2.LunaSectionGridPlateEffect

/-! Account for all tests, including invalid scales, and sum their actual contributions. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount (validScales validScale_length)
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}

def stepFee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  if i ∈ validScales (axes z) (ell z.val.n) β then passFee F h z (dispatch z v β i) else 0

def stepValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) (i : ℕ) :
    Plate z :=
  if i ∈ validScales (axes z) (ell z.val.n) β then
    portion z v adj (targets z v β i) D else 0

def tourFee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :=
  (ell z.val.n+1)*(z.val.cold h+1) +
    ∑ i ∈ validScales (axes z) (ell z.val.n) β, passFee F h z (dispatch z v β i)

def tourValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) : Plate z :=
  ∑ i ∈ validScales (axes z) (ell z.val.n) β, portion z v adj (targets z v β i) D

theorem valid_subset (z : WideJob p d b) (β : ℕ) :
    validScales (axes z) (ell z.val.n) β ⊆ range (ell z.val.n+1) :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le
    (SparseCount.depth_le (height_lt _) (axes_le z) (validScale_length hi)))

theorem sum_scales {R : Type} [AddCommMonoid R] (z : WideJob p d b) (β : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (ell z.val.n+1), if i ∈ validScales (axes z) (ell z.val.n) β
      then f i else 0) = ∑ i ∈ validScales (axes z) (ell z.val.n) β, f i := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (valid_subset z β)]

theorem tour_fee (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :
    (∑ i ∈ range (ell z.val.n+1), (z.val.cold h + stepFee F h z v β i + 1)) =
      tourFee F h z v β := by
  simp only [add_right_comm (z.val.cold h) _ 1,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,tourFee,stepFee,sum_scales,mul_add]

theorem tour_value (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) :
    (∑ i ∈ range (ell z.val.n+1), stepValue z v β adj D i) = tourValue z v β adj D :=
  sum_scales z β (fun i => portion z v adj (targets z v β i) D)

end
end BSV2.RAM.GridRun.Job.WideJob
