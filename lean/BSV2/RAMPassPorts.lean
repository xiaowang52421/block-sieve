import BSV2.RAMPassState

/-! Derive all live addresses from the size registers. Use the same location layout for both directions. -/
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

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H

theorem bank : Frozen Γ (fun y => bankAt (loc y)) :=
  ((H.low.add (.const 1)).add (.const 1)).add (.const 1)

theorem sheet : Frozen Γ (fun y => sheetAt (u y) (q y) (loc y)) := H.dims.fast_end H.bank

theorem tray : Frozen Γ (fun y => trayAt (u y) (q y) (s y) (loc y)) :=
  H.sheet.add ((shape.cols.scope H.live).mul H.dims.span)

theorem stack : Frozen Γ (fun y => stackAt (u y) (q y) (s y) (loc y)) :=
  H.tray.add ((H.dims.rows.mul H.req.groups).mul
    ((point_count (u:=u) H.live).mul (order_fast (u:=u) H.live)))

theorem tracks (d' : Bool) :
    Express Γ (fun y => { (q y).expand (aux (u y) (q y)) with adj:=d' }) :=
  ⟨H.req.origin,H.req.lo,H.req.hi,H.req.ref,H.dims.rank.mul H.req.groups,
    H.req.width,H.req.band,H.req.neg,.const d'.toNat,H.req.rev⟩

end Pass

theorem Above.lower {a t : ℕ} (p : Above t m w) (h : a≤t) : Above a m w := by
  obtain ⟨_,hk⟩ := p
  exact .of_keeps hk h

end WideJob
end

end BSV2.RAM.Main.Job
