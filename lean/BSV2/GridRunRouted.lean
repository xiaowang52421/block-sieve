import BSV2.LunaSectionGridSheetReverse

/-! The two orientations of one coded bundle with a common lane interpretation. -/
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

variable [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

abbrev BundleInput (z : WideJob p d b) (v : Request) (β : ℕ) := Blocks z v (blockCount z v β)

namespace AtScale

def routed (e : AtScale z v β i) (adj : Bool) (D : BundleInput z v β) :=
  if adj then e.back D else e.front D

theorem routed_lane (e : AtScale z v β i) (adj : Bool) (D : BundleInput z v β)
    (t : OutputAt z v β) (g : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (e.routed adj D t) g l =
      if adj then (action z v).transpose.mulVec (Row.pick (targets z v β i) (Slice.lane (D t) g l))
      else Row.pick (targets z v β i) ((action z v).mulVec (Slice.lane (D t) g l)) := by
  cases adj
  · exact e.front_lane D t g l
  exact e.back_lane D t g l

end AtScale

end WideJob
end

end BSV2.RAM.GridRun.Job
