import BSV2.RAMTourExpress

/-! A full scan of the loop indices pays for every test, and contributes precisely once per successful scale. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

def stepFee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  if i ∈ validScales (axes z) (ell z.val.n) β then passFee F h z (dispatch z v β i) else 0

def stepValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) (i : ℕ) :
    Plate z :=
  if i ∈ validScales (axes z) (ell z.val.n) β then
    portion z v adj (targets z v β i) D else 0

def tourFee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :=
  (ell z.val.n+1)*(z.val.cold h+1) +
    ∑ i ∈ validScales (axes z) (ell z.val.n) β, passFee F h z (dispatch z v β i)

def tourValue (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) : Plate z :=
  ∑ i ∈ validScales (axes z) (ell z.val.n) β, portion z v adj (targets z v β i) D

omit [Fact (1<p^(d+1))] in
theorem valid_subset (z : WideJob p d b) (β : ℕ) :
    validScales (axes z) (ell z.val.n) β ⊆ range (ell z.val.n + 1) :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le
    (SparseCount.depth_le (height_lt _) (axes_le z) (validScale_length hi)))

omit [Fact (1<p^(d+1))] in
theorem sum_scales {R : Type} [AddCommMonoid R] (z : WideJob p d b) (β : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (ell z.val.n+1), if i ∈ validScales (axes z) (ell z.val.n) β
      then f i else 0) = ∑ i ∈ validScales (axes z) (ell z.val.n) β, f i := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (valid_subset z β)]

theorem tour_fee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) (β : ℕ) :
    (∑ i ∈ range (ell z.val.n+1), (z.val.cold h + stepFee F h z v β i + 1)) =
      tourFee F h z v β := by
  simp only [add_right_comm (z.val.cold h) _ 1,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,tourFee,stepFee,sum_scales,mul_add]

theorem tour_value (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool) (D : Plate z) :
    (∑ i ∈ range (ell z.val.n+1), stepValue z v β adj D i) = tourValue z v β adj D :=
  sum_scales z β (fun i => portion z v adj (targets z v β i) D)

end WideJob
end

end BSV2.RAM.Main.Job
