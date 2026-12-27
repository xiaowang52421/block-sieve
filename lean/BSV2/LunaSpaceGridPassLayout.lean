import BSV2.RAMVanderBank
import BSV2.LunaEdgesGridSheetFlat
import BSV2.LunaSectionGridSheetLayouts
import BSV2.LunaReachGridPositions

/-! Locations for the parameter bank, sheet, tray and scan stack. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}

def bankAt (a : ℕ) := a+1+1+1

def endBank (z : WideJob p d b) (v : Request) (a : ℕ) :=
  BSV2.RAM.Hankel.edge (aux z v) (samples z v) a

def sheetAt (z : WideJob p d b) (v : Request) (a : ℕ) := endBank z v (bankAt a)

def trayAt (z : WideJob p d b) (v : Request) (β a : ℕ) := sheetAt z v a + sheetSize z v β

def stackAt (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  trayAt z v β a + cells z v (blockCount z v β)

def past (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  stackAt z v β a + cells z v (columns z v)

theorem prep_le (z : WideJob p d b) (v : Request) (a : ℕ) : a≤endBank z v a :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

theorem sheet_after (z : WideJob p d b) (v : Request) (a : ℕ) :
    a≤sheetAt z v a := (show a≤bankAt a by unfold bankAt; omega).trans (prep_le z v _)

theorem tray_after (z : WideJob p d b) (v : Request) (β a : ℕ) :
    a≤trayAt z v β a := (sheet_after z v a).trans (Nat.le_add_right ..)

theorem stack_after (z : WideJob p d b) (v : Request) (β a : ℕ) :
    trayAt z v β a≤stackAt z v β a := Nat.le_add_right ..

end
end BSV2.RAM.GridRun.Job.WideJob

