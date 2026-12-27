import BSV2.GridRunSampleTypes
import BSV2.GenSlotsCompute

/-! Select the active grid rows and their interpolation coefficients. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
noncomputable section

variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

structure AtScale (z : WideJob p d b) (v : Request) (β i : ℕ) : Prop where
  valid : i ∈ validScales (axes z) (ell z.val.n) β
  width : v.width=2^i

abbrev OutputAt (z : WideJob p d b) (v : Request) (β : ℕ) := Fin (blockCount z v β)
abbrev InputAt [Fact p.Prime] (z : WideJob p d b) (v : Request) := Fin (samples z v) × Fin (aux z v)

def rowsAt (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  assigned (scores z v) (ell z.val.n) β i

namespace AtScale

theorem pos (e : AtScale z v β i) : 1 ≤ i := (mem_validScales.mp e.valid).1.1

theorem width_pos (e : AtScale z v β i) : 0 < v.width := by
  rw [e.width]
  positivity

theorem count (e : AtScale z v β i) : blockCount z v β ≤ samples z v := by
  unfold blockCount samples
  rw [e.width]
  exact (mem_validScales.mp e.valid).2

theorem enough (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i) :
    Enough (blockCount z v β) (samples z v)
      (active (scores z v) (ell z.val.n) v.width x) := by
  refine ⟨?_,filter_subset ..⟩
  unfold blockCount
  rw [e.width]
  exact (mem_filter.mp (SparseCount.assigned_scale e.pos hx)).2

def matrixAt [Fact p.Prime] (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (c : InputAt z v) :=
  Slots.padded (Curve.basis p d (samples z v)) (Curve.rank_pos p d _)
    (Curve.point p d _) (e.enough x hx).pick t c

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob


