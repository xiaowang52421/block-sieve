import BSV2.LunaMovesGridPull
import BSV2.LunaEdgesGridSheetSource
import BSV2.LunaSectionGridSheetApply

/-! Apply the stored coefficient sheet in either orientation. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc src dst : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}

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
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y)
      (blockCount (u y) (q y) (s y)) (columns (u y) (q y))) (fun y w =>
        Keeps (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y))) (Γ.mem y) w ∧
        PackedRows w (dst y) ((e y).release (D y))) := by
  have hc := hs.slots.mul hs.rank
  exact Mixer.run hx hz hs.rows.num hG (order_fast t) hc
    (point_count t) ((width b).scope t) (t.wide (bitSpace b _))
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
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y)
      (columns (u y) (q y)) (blockCount (u y) (q y) (s y))) (fun y w =>
        Keeps (dst y) (cells (u y) (q y) (columns (u y) (q y))) (Γ.mem y) w ∧
        PackedRows w (dst y) ((e y).injectRows (D y))) := by
  have hc := hs.slots.mul hs.rank
  exact Mixer.run hx hz hc.num hG (order_fast t) hs.rows
    (point_count t) ((width b).scope t) (t.wide (bitSpace b _))
    (sheet_source (u:=u) (e:=e) t hs ha path tab ht hl).transpose hd hn

end
end BSV2.RAM.GridRun.Job.WideJob


