import BSV2.LunaSelectGridEngine
import BSV2.AppendixScaleFactorySliceWork

/-! A segment and a sample address are selected at run time. One common logical request is used for dense, coded and transposed calls. -/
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

structure Request where
  origin : ℕ
  lo : ℕ
  hi : ℕ
  ref : ℕ
  groups : ℕ
  width : ℕ
  band : ℕ
  neg : Bool
  adj : Bool
  rev : Bool

structure Express (Γ : Frame X) (q : X → Request) : Prop where
  origin : Frozen Γ (fun y => (q y).origin)
  lo : Frozen Γ (fun y => (q y).lo)
  hi : Frozen Γ (fun y => (q y).hi)
  ref : Frozen Γ (fun y => (q y).ref)
  groups : Frozen Γ (fun y => (q y).groups)
  width : Frozen Γ (fun y => (q y).width)
  band : Frozen Γ (fun y => (q y).band)
  neg : Frozen Γ (fun y => (q y).neg.toNat)
  adj : Frozen Γ (fun y => (q y).adj.toNat)
  rev : Frozen Γ (fun y => (q y).rev.toNat)

variable {q : X → Request}

theorem Express.scope (e : Express Γ q) (t : Live Γ Δ g) :
    Express Δ (fun y => q (g y)) :=
  ⟨e.origin.scope t,e.lo.scope t,e.hi.scope t,e.ref.scope t,e.groups.scope t,e.width.scope t,e.band.scope t,
    e.neg.scope t,e.adj.scope t,e.rev.scope t⟩

def Request.board (v : Request) (c : ℕ) (n : ℕ) := Slice.boardAt n (2*c) v.origin
def Request.data (v : Request) (c : ℕ) (n : ℕ) := Slice.dataAt n (2*c) v.origin


def sectionMatrix (z : WideJob p d b) (v : Request) :=
  Tensor.chain (sectionOf v.lo v.hi ((engine p d b).list z))

theorem section_eval (z : WideJob p d b) (v : Request) (i) :
    Sync.run ((engine p d b).slice z v.lo v.hi i) (clockAt z) =
      (sectionMatrix z v i).mulVec :=
  (engine p d b).slice_act z v.lo v.hi i

def scores (z : WideJob p d b) (v : Request) :=
  weights ((engine p d b).reference z v.ref) v.neg

abbrev AddressAt (z : WideJob p d b) := SparseCount.Address ((engine p d b).grid z)
abbrev Site (z : WideJob p d b) := AddressAt z × Fin (rankAt z)
abbrev Lot (z : WideJob p d b) (v : Request) :=
  Slice.Batch ((engine p d b).grid z) (p^(d+1)) (rankAt z) v.groups z.val.lanes

def response (op : Slice.Mode) (z : WideJob p d b) (v : Request) (D : Lot z v) : Lot z v :=
  op.apply (ambient z) (sectionMatrix z v) (scores z v) (chunk (axes z) v.width v.band)
    (ell z.val.n) v.adj v.rev D

def params (z : WideJob p d b) (v : Request) : Slice.Call :=
  ⟨z.val.n,z.val.S,v.origin,z.val.lanes,axes z,strideAt z,points z,rankAt z,clockAt z,
    v.groups,v.width,v.band,v.neg,v.adj,v.rev⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
