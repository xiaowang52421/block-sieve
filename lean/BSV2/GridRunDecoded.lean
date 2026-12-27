import BSV2.GridRunSamples
import BSV2.GenSlotsIndex

/-! The chosen interpolation code reconstructs every designated row. Its rank, samples and slot order are those used by the running batch. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
open SparseCount (scanWork denseCap extDegree)
open Gen.Slots
variable {a β : ℕ}

def bands (z : WideJob p d b) (v : Request) (o : Site z) :=
  SparseCount.active (scores z v) (ell z.val.n) v.width o.1

theorem coverage (ha : 1≤a) (hw : v.width=2^a) (o : ↥(targets z v β a)) :
    Enough (need (ell z.val.n) β v.width) (samples z v) (bands z v o.val) := by
  refine ⟨?_,filter_subset ..⟩
  unfold bands
  rw [hw]
  exact (mem_filter.mp (SparseCount.assigned_scale ha (Coding.strip_mem.mp o.property))).2

def firstSlots (ha : 1≤a) (hw : v.width=2^a) (o : ↥(targets z v β a)) :=
  (coverage ha hw o).pick

theorem firstSlots_hits (ha : 1≤a) (hw : v.width=2^a) (o : ↥(targets z v β a)) (j) :
    o.val ∈ selectedSites z v (firstSlots ha hw o j).val := by
  apply Coding.strip_mem.mpr
  have pos : 0<v.width := by rw [hw]; positivity
  exact (SparseCount.active_iff (scores z v) (ell z.val.n) o.val.1 pos
    (firstSlots ha hw o j).isLt).mp ((coverage ha hw o).mem j)

end

section
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable {z : WideJob p d b} {v : Request}
open SparseCount (scanWork denseCap extDegree)
open Gen.Slots
variable {a β : ℕ}

variable [Fact p.Prime]

def packets (D : Fin (blockCount z v β) → Lot z v) : Series z (v.expand (aux z v)) :=
  merge (coded (Curve.basis p d _) (Curve.point p d _) D)

def decoded (ha : 1≤a) (hw : v.width=2^a) (Y : Series z (v.expand (aux z v)))
    (i : Fin v.groups) (l : Fin z.val.lanes) (o : ↥(targets z v β a))
    (t : Fin (blockCount z v β)) :=
  Coding.recovery (Curve.basis p d _) (Curve.rank_pos p d _) (Curve.point p d _)
    (targets z v β a) (firstSlots ha hw) (extract (separate Y) i l) (o,t)

theorem chosen_correct (ha : 1≤a) (hw : v.width=2^a) (hf : v.adj=false)
    (D : Fin (blockCount z v β) → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (o : ↥(targets z v β a)) (t : Fin (blockCount z v β)) :
    decoded ha hw (answers z (v.expand (aux z v)) (packets D)) i l o t =
      (action z v).mulVec (Slice.lane (D t) i l) o.val := by
  unfold decoded packets aux
  rw [answers_merge]
  erw [separate_merge (z:=z) (v:=v),coded_answers (z:=z) (v:=v) _ hf]
  exact Coding.recovery_spec (Curve.basis p d _) (Curve.rank_pos p d _)
    (Curve.distinct p d _) (action z v) (fun j => selectedSites z v j.val)
    (targets z v β a) (firstSlots ha hw) (fun r => (coverage ha hw r).injective)
    (firstSlots_hits ha hw) (coefficients D i l) (o,t)

end

end WideJob
end

end BSV2.RAM.GridRun.Job
