import BSV2.RAMPassChain

/-! The mathematical action and its adjoint are implemented by two fixed in-place programs. -/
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

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem run (F : Provider (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).routed adj (D y)) w) := by
  cases adj
  · exact H.front F h hc hd
  exact H.back F h hc hd

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
