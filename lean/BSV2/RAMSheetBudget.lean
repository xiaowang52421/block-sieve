import BSV2.RAMSheetSupport

/-! Both directions of the implemented sheet fit six times the original scan charge. -/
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

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
open SparseCount (extDegree scanWork denseCap scan)

def scanBill (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request) :=
  v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
    (scores z v) (ell z.val.n) v.width p

theorem full_volume (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request) :
    samples z v * (points z * rankAt z) ≤ sumScan F z v := by
  have h : samples z v * (points z * rankAt z) =
      ∑ _j ∈ range (samples z v), (points z * rankAt z) := by
    rw [sum_const,card_range,smul_eq_mul]
  rw [h]
  exact sum_le_sum fun j _ =>
    (floor_span (n:=z.val.n) (l:=v.width) (F.nonneg z.val.n)).trans (Nat.le_add_right ..)

theorem column_bill (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request) :
    cells z v (columns z v) ≤ 2*scanBill F z v := by
  change samples z v * aux z v * v.groups * _ ≤
    2*(v.groups*(extDegree p (samples z v)*sumScan F z v))
  calc
    _ = v.groups*(aux z v*(samples z v*(points z*rankAt z))) := by ring
    _ ≤ v.groups*(2*extDegree p (samples z v)*sumScan F z v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Curve.rank_le ..) (full_volume F z v))
    _ = _ := by ring

omit [Fact (1<p^(d+1))] in
theorem AtScale.columns_le (e : AtScale z v β i) :
    blockCount z v β ≤ columns z v :=
  e.count.trans (Nat.le_mul_of_pos_right _ (Curve.rank_pos ..))

theorem AtScale.sheet_fees (e : AtScale z v β i) (F : Provider (p^(d+1))) :
    mixedFee z v β i (blockCount z v β) (columns z v) ≤ 6*scanBill F z v ∧
    mixedFee z v β i (columns z v) (blockCount z v β) ≤ 6*scanBill F z v := by
  have h : 3*cells z v (columns z v) ≤ 6*scanBill F z v := by
    have := column_bill F z v
    omega
  have hx := Nat.mul_le_mul_right (columns z v) e.small
  exact ⟨(mix_estimate hx e.columns_le).trans h,
    (mix_estimate ((Nat.mul_right_comm ..).le.trans hx) le_rfl).trans h⟩

end WideJob
end

end BSV2.RAM.Main.Job
