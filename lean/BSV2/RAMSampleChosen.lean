import BSV2.GenSlotsIndex
import BSV2.RAMSampleCurve

/-! The first k actual hits of each address specify every index of the decoder. No existential choice of slots remains. -/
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

open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable [Fact (1<p^(d+1))]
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

end WideJob
end

end BSV2.RAM.Main.Job
