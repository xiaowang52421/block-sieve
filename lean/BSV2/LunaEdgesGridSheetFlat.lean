import BSV2.LunaEdgesGridSheetRows
import BSV2.RAMSheetFlat

/-! Flatten the sheet in row-major order and recover its indexed tickets. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section

variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def sheetSize (z : WideJob p d b) (v : Request) (β : ℕ) :=
  z.val.P.N * spanSize z v β

def AtScale.lineAt (e : AtScale z v β i) (k : ℕ) :=
  e.entries (k / spanSize z v β) (k % spanSize z v β)

def AtScale.Stored (e : AtScale z v β i) (a : ℕ) (w : Mem) :=
  ∀ (j : Fin z.val.P.N) (k : Place z v β),
    w (a+(j.val*spanSize z v β+(placeKey z v β k).val)) = e.ticket (access z j) k

theorem AtScale.stored {a : ℕ} {w : Mem} (e : AtScale z v β i)
    (h : ArrayAt w a (sheetSize z v β) e.lineAt) : e.Stored a w := by
  intro j k
  exact (BSV2.RAM.Main.Job.WideJob.lookup_rect (F:=e.entries) (M:=z.val.P.N)
    (N:=spanSize z v β) h j.isLt (placeKey z v β k).isLt).trans (e.lookup j k)

variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {q : X → Request} {s l : X → ℕ}

theorem Survey.table (h : Survey Ξ u q s l) :
    Table Ξ (fun y => sheetSize (u y) (q y) (s y)) (fun y => (h.spec y).lineAt) :=
  h.rows.table h.span.count

end
end BSV2.RAM.GridRun.Job.WideJob
