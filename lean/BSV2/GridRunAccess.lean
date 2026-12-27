import BSV2.GridRunRequest
import BSV2.LunaSpaceGridShape
import BSV2.GridRunKernel

/-! The thirty-six call arguments are evaluated in the caller, from the fixed input header and the ten fields of the runtime request. -/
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

variable {q : X → Request} {z : WideJob p d b} {v : Request}

theorem point_count (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => points (u y)) := (shape b).cols.scope t

theorem stride_frozen : Frozen (frame p d b) (fun x => x.P.F) :=
  (b.header_frozen 5).scope (linkFrame p d b)

theorem express_call (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) :
    Slice.Available Γ (fun y => params (u y) (q y)) :=
  ⟨input_size b t,(shape b).resolution t,e.origin.num,width b t,axes_frozen b t,
    stride_frozen t,(shape b).cols t,(shape b).rank t,clock_frozen b t,e.groups.num,
    e.width.num,e.band.num,scale_reg b t,e.neg.num,e.adj.num,e.rev.num⟩

def volume (z : WideJob p d b) (v : Request) := v.groups*(points z*rankAt z)

theorem Request.order (v : Request) (c n : ℕ) :
    v.origin≤v.board c n ∧ v.board c n≤v.data c n :=
  ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem Express.data (c : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) : Frozen Γ (fun y => (q y).data c (u y).val.n) := by
  intro Y Δ f v
  have n := (input_size b (t.trans v)).add (.const 2)
  exact ((e.origin v).add (Slice.powQuick n (2*c+1))).add (Slice.powQuick n (2*c+3))

theorem order_fast (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => rankAt (u y)) := (shape b).rank.scope t

theorem volume_fast (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) : Frozen Γ (fun y => volume (u y) (q y)) :=
  e.groups.mul ((point_count (u:=u) t).mul (order_fast (u:=u) t))

end WideJob
end

end BSV2.RAM.GridRun.Job
