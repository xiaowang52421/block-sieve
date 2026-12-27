import BSV2.RAMSheetApply

/-! Run either orientation of the sparse decoding sheet with an explicit support-sensitive charge. -/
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
variable {src : X → ℕ}

theorem release_run (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Frozen Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ht : ∀ y, countAt (u y) ≤ dst y)
    (hl : ∀ y, loc y + sheetSize (u y) (q y) (s y) ≤ dst y)
    (hx : Frozen Γ src) (hz : Frozen Γ dst) (hG : Frozen Γ (fun y => (q y).groups))
    {D : ∀ y, StripeData (u y) (q y) (columns (u y) (q y))}
    (hd : ∀ y, PackedRows (Γ.mem y) (src y) (D y))
    (hn : ∀ y, Separate (src y) (cells (u y) (q y) (columns (u y) (q y)))
      (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y)))) :
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y) (blockCount (u y) (q y) (s y)) (columns (u y) (q y)))
      (fun y w => Keeps (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y))) (Γ.mem y) w ∧
        PackedRows w (dst y) ((e y).release (D y))) := by
  have hc := hs.slots.mul hs.rank
  exact Mixer.run hx hz hs.rows.num hG (order_fast (u:=u) t) hc
    (point_count (u:=u) t) (width.scope t) (t.wide (bitSpace _))
    (sheet_source (u:=u) (e:=e) t hs ha path tab ht hl) hd hn

theorem injectRows_run (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Frozen Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ht : ∀ y, countAt (u y) ≤ dst y)
    (hl : ∀ y, loc y + sheetSize (u y) (q y) (s y) ≤ dst y)
    (hx : Frozen Γ src) (hz : Frozen Γ dst) (hG : Frozen Γ (fun y => (q y).groups))
    {D : ∀ y, StripeData (u y) (q y) (blockCount (u y) (q y) (s y))}
    (hd : ∀ y, PackedRows (Γ.mem y) (src y) (D y))
    (hn : ∀ y, Separate (src y) (cells (u y) (q y) (blockCount (u y) (q y) (s y)))
      (dst y) (cells (u y) (q y) (columns (u y) (q y)))) :
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y) (columns (u y) (q y)) (blockCount (u y) (q y) (s y)))
      (fun y w => Keeps (dst y) (cells (u y) (q y) (columns (u y) (q y))) (Γ.mem y) w ∧
        PackedRows w (dst y) ((e y).injectRows (D y))) := by
  have hc := hs.slots.mul hs.rank
  exact Mixer.run hx hz hc.num hG (order_fast (u:=u) t) hs.rows
    (point_count (u:=u) t) (width.scope t) (t.wide (bitSpace _))
    (sheet_source (u:=u) (e:=e) t hs ha path tab ht hl).transpose hd hn

end WideJob
end

end BSV2.RAM.Main.Job
