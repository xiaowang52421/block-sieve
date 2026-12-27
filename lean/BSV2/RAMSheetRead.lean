import BSV2.RAMSheetPhysical

/-! Single-word constant-time lookup of a ticket through the surviving inverse chart. -/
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

variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

structure Sizes (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request) (s : X → ℕ) : Prop where
  rows : Frozen Γ (fun x => blockCount (u x) (q x) (s x))
  slots : Frozen Γ (fun x => samples (u x) (q x))
  rank : Frozen Γ (fun x => aux (u x) (q x))

namespace Sizes
omit [Fact (1<p^(d+1))]

theorem scope (h : Sizes Γ u q s) (t : Live Γ Δ g) :
    Sizes Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y)) :=
  ⟨h.rows.scope t,h.slots.scope t,h.rank.scope t⟩

theorem span (h : Sizes Γ u q s) :
    Frozen Γ (fun x => spanSize (u x) (q x) (s x)) :=
  h.rows.mul (h.slots.mul h.rank)

end Sizes

theorem read_ticket (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Quick Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ck : Quick Γ (fun y => (k y).val))
    {w : ∀ y, Place (u y) (q y) (s y)}
    (cw : Quick Γ (fun y => (placeKey (u y) (q y) (s y) (w y)).val)) :
    Quick Γ (fun y => (e y).ticket ((code (u y)).symm (k y)) (w y)) := by
  have cr := AddrTable.read (e:=fun y => (chart (u y)).symm) (i:=k)
    ((tables.add shape.cols) t) (shape.cols t).wide ck (fun y => (path y).2)
  apply (ha.add ((cr.mul hs.span.num).add cw)).read _ ((Bound.const (p^(d+1))).mono
    fun y => (e y).ticket_le _ _)
  intro y
  have b' := tab y ((chart (u y)).symm (k y)) (w y)
  rw [unchart] at b'
  exact b'

end WideJob
end

end BSV2.RAM.Main.Job
