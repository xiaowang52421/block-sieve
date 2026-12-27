import BSV2.RAMWarmLayers

/-! The chosen program interval, reference matching and scan index can all
vary during a single run. The three direction bits are independent. -/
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

def Request.board (v : Request) (c : ℕ) (n : ℕ) := Slice.boardAt n c v.origin
def Request.data (v : Request) (c : ℕ) (n : ℕ) := Slice.dataAt n c v.origin

def params (z : WideJob p d b) (v : Request) :=
  {call z v.rev with t:=v.origin,k:=v.groups,D:=v.width,j:=v.band,neg:=v.neg,adj:=v.adj}

theorem express_call (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y)) :
    Slice.Available Γ (fun y => params (u y) (q y)) := by
  have a := available (u:=u) false t g
  exact ⟨a.input,a.resolution,e.origin.num,a.lanes,a.axes,a.stride,a.volume,a.order,a.ticks,
    e.groups.num,e.width.num,e.band.num,a.level,e.neg.num,e.adj.num,e.rev.num⟩

structure Admissible (c : ℕ) (z : WideJob p d b) (v : Request) : Prop where
  start : baseAt z ≤ v.origin
  room : v.origin ≤ (z.val.n+2)^c
  tick : v.ref < clockAt z
  length : v.groups ≤ (z.val.n+2)^c
  pos : 0<v.width
  block : v.band < axes z/v.width

end WideJob
end

end BSV2.RAM.Main.Job
