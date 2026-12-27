import BSV2.LunaMovesGridMachine
import BSV2.LunaSectionGridSheetBlocks

/-! Interpret the two orientations as actual blocks and stacks. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc src dst : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)}

theorem receive_run (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Frozen Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ht : ∀ y, countAt (u y) ≤ dst y)
    (hl : ∀ y, loc y + sheetSize (u y) (q y) (s y) ≤ dst y)
    (hx : Frozen Γ src) (hz : Frozen Γ dst) (hG : Frozen Γ (fun y => (q y).groups))
    {D : ∀ y, Expanded (u y) (q y)}
    (hd : ∀ y, Stack (u y) ((q y).expand (aux (u y) (q y))) (src y) (D y) (Γ.mem y))
    (hn : ∀ y, Separate (src y) (cells (u y) (q y) (columns (u y) (q y)))
      (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y)))) :
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y)
      (blockCount (u y) (q y) (s y)) (columns (u y) (q y))) (fun y w =>
      Keeps (dst y) (cells (u y) (q y) (blockCount (u y) (q y) (s y))) (Γ.mem y) w ∧
      Tray (u y) (q y) (dst y) ((e y).receive (D y)) w) := by
  refine (release_run (u:=u) (e:=e) t hs ha path tab ht hl hx hz hG
    (D:=fun y => asRows (ravel (D y)))
    (fun y => (tray_rows _).mp ((stack_flat _).mp (hd y))) hn).post ?_
  intro y w hw
  refine ⟨hw.1,(tray_rows _).mpr ?_⟩
  rw [AtScale.receive,rows_blocks]
  exact hw.2

theorem sendRows_run (t : Live (frame p d b) Γ (fun y => (u y).val)) (hs : Sizes Γ u q s)
    (ha : Frozen Γ loc)
    (path : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (tab : ∀ y, (e y).Stored (loc y) (Γ.mem y))
    (ht : ∀ y, countAt (u y) ≤ dst y)
    (hl : ∀ y, loc y + sheetSize (u y) (q y) (s y) ≤ dst y)
    (hx : Frozen Γ src) (hz : Frozen Γ dst) (hG : Frozen Γ (fun y => (q y).groups))
    {D : ∀ y, Blocks (u y) (q y) (blockCount (u y) (q y) (s y))}
    (hd : ∀ y, Tray (u y) (q y) (src y) (D y) (Γ.mem y))
    (hn : ∀ y, Separate (src y) (cells (u y) (q y) (blockCount (u y) (q y) (s y)))
      (dst y) (cells (u y) (q y) (columns (u y) (q y)))) :
    Work Γ (fun y => mixedFee (u y) (q y) (s y) (l y)
      (columns (u y) (q y)) (blockCount (u y) (q y) (s y))) (fun y w =>
      Keeps (dst y) (cells (u y) (q y) (columns (u y) (q y))) (Γ.mem y) w ∧
      Stack (u y) ((q y).expand (aux (u y) (q y))) (dst y) ((e y).sendRows (D y)) w) := by
  refine (injectRows_run (u:=u) (e:=e) t hs ha path tab ht hl hx hz hG
    (D:=fun y => asRows (D y)) (fun y => (tray_rows _).mp (hd y)) hn).post ?_
  intro y w hw
  refine ⟨hw.1,(stack_flat _).mpr ((tray_rows _).mpr ?_)⟩
  rw [AtScale.sendRows,ravel_lay,rows_blocks]
  exact hw.2

end
end BSV2.RAM.GridRun.Job.WideJob
