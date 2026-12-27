import BSV2.LunaEdgesGridSheetFlat
import BSV2.RAMSheetBill
import BSV2.LunaEdgesGridPrepare

/-! Generate and charge the complete interpolation sheet in the running frame. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section

variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s l loc : X → ℕ}

theorem grid_points (p d : ℕ) (b : Family p d) :
    Calc (wideEnv p d b) (fun z => points z) :=
  (Read.reg 1 ((((Bound.identity (wideEnv p d b).words).raised b.C).mono
    (fun z => z.val.size.extent))) (fun _ => rfl)).calc

theorem grid_height (p d : ℕ) (b : Family p d) :
    Short (wideEnv p d b).toFrame (fun z => H z.val.n) :=
  (Bound.identity (wideEnv p d b).control).mono (fun _ => limit_height _)

def surveyOf (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y ≤ H (u y).val.n)
    (ht : ∀ y, (q y).ref < clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Survey (((warm p d b).view t).openAt ha.wide) u q s l := by
  let L := (warm p d b).view t
  have e0 := liftTo (u:=u) t ha.wide
  exact ⟨e0,(L.read ha.wide e.ref).calc,ht,(L.read ha.wide e.neg).calc,
    (L.read ha.wide hl).calc,(L.read ha.wide hs).calc,
    (e0.short (grid_height p d b)).mono bs,spec⟩

theorem survey_work (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (D : Survey (((warm p d b).view t).openAt ha.wide) u q s l) :
    ∃ k, Work Γ (fun y => (sheetSize (u y) (q y) (s y)+1)*limit (u y).val.n^k)
      (fun y w => Keeps (loc y) ((sheetSize (u y) (q y) (s y)+1)*limit (u y).val.n^k)
        (Γ.mem y) w ∧ (D.spec y).Stored (loc y) w) := by
  let L := (warm p d b).view t
  have c := ((grid_points p d b).scope D.link).mul D.span.count
  obtain ⟨k,h⟩ := L.array ha D.table c
  exact ⟨k,h.post fun y _ hw => ⟨hw.1,(D.spec y).stored hw.2⟩⟩

theorem compile_sheet (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y ≤ H (u y).val.n)
    (ht : ∀ y, (q y).ref < clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ (spec y).Stored (loc y) w) := by
  let D := surveyOf (u:=u) t e ha hl hs bs ht spec
  obtain ⟨k,hk⟩ := survey_work t ha D
  obtain ⟨j,hj⟩ := D.span.small
  apply charge_setup (f:=fun y => (u y).val) h (j+k)
    (hk.post fun y _ hw => ⟨⟨_,hw.1⟩,hw.2⟩)
  intro y
  rw [pow_add]
  exact BSV2.RAM.Main.Job.WideJob.rows_charge ((u y).property)
    (hj y) (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) _

end
end BSV2.RAM.GridRun.Job.WideJob

