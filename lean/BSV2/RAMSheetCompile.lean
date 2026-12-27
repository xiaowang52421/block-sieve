import BSV2.RAMSheetFlat

/-! Issue a uniform table generating command in the main program with explicit word and memory bounds. -/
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

def surveyOf (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y≤H (u y).val.n)
    (ht : ∀ y, (q y).ref<clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Survey (((warm p d b).view t).openAt ha.wide) u q s l := by
  let L := (warm p d b).view t
  let e0 := liftTo (u:=u) t ha.wide
  exact ⟨e0,(L.read ha.wide e.ref).calc,ht,(L.read ha.wide e.neg).calc,
    (L.read ha.wide hl).calc,(L.read ha.wide hs).calc,
    (((widen p d b).trans e0).short height_short).mono bs,spec⟩

theorem survey_work (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Quick Γ loc) (D : Survey (((warm p d b).view t).openAt ha.wide) u q s l) :
    ∃ k, Work Γ (fun y => (sheetSize (u y) (q y) (s y)+1)*limit (u y).val.n^k)
      (fun y w => Keeps (loc y) ((sheetSize (u y) (q y) (s y)+1)*limit (u y).val.n^k)
        (Γ.mem y) w ∧ (D.spec y).Stored (loc y) w) := by
  let L := (warm p d b).view t
  have c := (settings.period.scope D.link).mul D.span.count
  obtain ⟨k,h⟩ := L.array ha D.table c
  exact ⟨k,h.post fun y _ hw => ⟨hw.1,(D.spec y).stored hw.2⟩⟩

end WideJob
end

end BSV2.RAM.Main.Job
