import BSV2.RAMSampleChosenSpec
import BSV2.GenSlotsCompute

/-! One interpolation matrix per address, shared across all original basis coordinates, packed lanes and batches. -/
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

variable {z : WideJob p d b} {v : Request} {β i : ℕ}

structure AtScale (z : WideJob p d b) (v : Request) (β i : ℕ) : Prop where
  valid : i ∈ validScales (axes z) (ell z.val.n) β
  width : v.width=2^i

abbrev AddressAt (z : WideJob p d b) := SparseCount.Address ((engine p d b).grid z)
abbrev OutputAt (z : WideJob p d b) (v : Request) (β : ℕ) := Fin (blockCount z v β)
abbrev InputAt (z : WideJob p d b) (v : Request) := Fin (samples z v) × Fin (aux z v)

def rowsAt (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  assigned (scores z v) (ell z.val.n) β i

namespace AtScale

omit [Fact (1<p^(d+1))] in
theorem pos (e : AtScale z v β i) : 1 ≤ i := (mem_validScales.mp e.valid).1.1

omit [Fact (1<p^(d+1))] in
theorem width_pos (e : AtScale z v β i) : 0<v.width := by
  rw [e.width]
  positivity

omit [Fact (1<p^(d+1))] in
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

def matrixAt (e : AtScale z v β i) (x : AddressAt z) (hx : x ∈ rowsAt z v β i)
    (t : OutputAt z v β) (c : InputAt z v) :=
  Slots.padded (Curve.basis p d (samples z v)) (Curve.rank_pos p d _)
    (Curve.point p d _) (e.enough x hx).pick t c

end AtScale

end WideJob
end

end BSV2.RAM.Main.Job
