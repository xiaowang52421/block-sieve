import BSV2.LunaSectionGridSelectBase

/-! Lift the signed partition to the physical packed operator. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request}

theorem sum_portion_above (z : WideJob p d b) (v : Request) (adj : Bool)
    (β : ℕ) (hb : 0 < β) (hr : 2^(SparseCount.root (axes z) (ell z.val.n) β) ≤ axes z)
    (D : Plate z) :
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z v adj (targets z v β i) D) =
      portion z v adj (Coding.strip (rankAt z) (SparseCount.above (scores z v) univ β)) D := by
  funext g x l
  simp only [Finset.sum_apply, portion, fragment]
  cases adj with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs := Coding.sum_pick_assigned_grid (e:=rankAt z) (scores z v) (centered z v)
      (ell_pos _) hb (height_lt _) (axes_le z) (axes_pow z) hr
      ((action z v).mulVec (fun y => D g y l))
    simpa only [Finset.sum_apply, targets, axes] using congrFun hs x
  | true =>
    simp only [↓reduceIte]
    have hs := Coding.sum_pick_assigned_grid (e:=rankAt z) (scores z v) (centered z v)
      (ell_pos _) hb (height_lt _) (axes_le z) (axes_pow z) hr (fun y => D g y l)
    change (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      (action z v).transpose.mulVec
        (Row.pick (targets z v β i) (fun y => D g y l)) x) =
      (action z v).transpose.mulVec
        (Row.pick (Coding.strip (rankAt z) (SparseCount.above (scores z v) univ β))
          (fun y => D g y l)) x
    rw [← hs]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl

end
end BSV2.RAM.GridRun.Job.WideJob