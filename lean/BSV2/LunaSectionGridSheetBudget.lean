import BSV2.LunaSectionGridSheetSupport
import BSV2.GridRunSeries

/-! Both directions of the sheet fit the scan charge. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open SparseCount (extDegree scanWork denseCap)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def scanBill (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) :=
  v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n))
    (scores z v) (ell z.val.n) v.width p

theorem full_volume (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) :
    samples z v * (points z * rankAt z) ≤ sumScan F z v := by
  have h : samples z v * (points z * rankAt z) =
      ∑ _j ∈ range (samples z v), (points z * rankAt z) := by
    rw [sum_const,card_range,smul_eq_mul]
  rw [h]
  exact sum_le_sum fun j _ =>
    (floor_span (chargeExponent b) (n:=z.val.n) (l:=v.width) (F.nonneg z.val.n)).trans
      (Nat.le_add_right ..)

theorem column_bill [Fact p.Prime] (F : Kernel (p^(d+1))) (z : WideJob p d b) (v : Request) :
    cells z v (columns z v) ≤ 2*scanBill F z v := by
  change samples z v * aux z v * v.groups * _ ≤
    2*(v.groups*(extDegree p (samples z v)*sumScan F z v))
  calc
    _ = v.groups*(aux z v*(samples z v*(points z*rankAt z))) := by ring
    _ ≤ v.groups*(2*extDegree p (samples z v)*sumScan F z v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Curve.rank_le ..) (full_volume F z v))
    _ = _ := by ring

theorem AtScale.columns_le [Fact p.Prime] (e : AtScale z v β i) :
    blockCount z v β ≤ columns z v :=
  e.count.trans (Nat.le_mul_of_pos_right _ (Curve.rank_pos ..))

theorem AtScale.sheet_fees [Fact p.Prime] (e : AtScale z v β i) (F : Kernel (p^(d+1))) :
    mixedFee z v β i (blockCount z v β) (columns z v) ≤ 6*scanBill F z v ∧
    mixedFee z v β i (columns z v) (blockCount z v β) ≤ 6*scanBill F z v := by
  have h : 3*cells z v (columns z v) ≤ 6*scanBill F z v := by
    have := column_bill F z v
    omega
  have hx := Nat.mul_le_mul_right (columns z v) e.small
  exact ⟨(mix_estimate hx e.columns_le).trans h,
    (mix_estimate ((Nat.mul_right_comm ..).le.trans hx) le_rfl).trans h⟩

end
end BSV2.RAM.GridRun.Job.WideJob