import BSV2.RAMSheetEncode
import BSV2.RAMSheetPull
import BSV2.RAMSheetExecution

/-! A complete scale call has one reusable parameter area, one data tray, a stack of scans, and high scratch. -/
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

def bankAt (a : ℕ) := a+1+1+1
def sheetAt (z : WideJob p d b) (v : Request) (a : ℕ) :=
  endBank z v (bankAt a)
def trayAt (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  sheetAt z v a + sheetSize z v β
def stackAt (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  trayAt z v β a + cells z v (blockCount z v β)
def past (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  stackAt z v β a + cells z v (columns z v)

structure FitsPass (c : ℕ) (z : WideJob p d b) (v : Request) (β a : ℕ) : Prop where
  start : baseAt z ≤ a
  space : past z v β a ≤ v.origin
  cap : v.origin ≤ (z.val.n+2)^c
  tick : v.ref < clockAt z
  groups : 0<v.groups
  limit : aux z v*v.groups ≤ (z.val.n+2)^c

omit [Fact (1<p^(d+1))]

theorem sheet_after (z : WideJob p d b) (v : Request) (a : ℕ) :
    a≤sheetAt z v a := (show a≤bankAt a by unfold bankAt;omega).trans (prep_le z v _)

theorem tray_after (z : WideJob p d b) (v : Request) (β a : ℕ) :
    a≤trayAt z v β a := (sheet_after z v a).trans (Nat.le_add_right ..)

theorem stack_after (z : WideJob p d b) (v : Request) (β a : ℕ) :
    trayAt z v β a ≤ stackAt z v β a := Nat.le_add_right ..

theorem FitsPass.tray (h : FitsPass c z v β a) :
    countAt z<trayAt z v β a := h.start.trans (tray_after _ _ _ _)

theorem FitsPass.block_room (h : FitsPass c z v β a) :
    trayAt z v β a + blockCount z v β*volume z v ≤ v.origin := by
  rw [← cells_mul]
  exact (Nat.le_add_right ..).trans h.space

theorem FitsPass.scan_room (h : FitsPass c z v β a) :
    stackAt z v β a + columns z v*volume z v ≤ v.origin := by
  rw [← cells_mul]
  exact h.space

theorem FitsPass.scans (h : FitsPass c z v β a) (e : AtScale z v β i) (b' : Bool) :
    Span c z {v.expand (aux z v) with adj:=b'} (stackAt z v β a) := by
  refine ⟨h.tray.trans_le (stack_after ..),?_,h.cap,h.tick,h.limit,e.width_pos⟩
  have q := h.space
  rw [past,expanded_cells] at q
  exact q

end WideJob
end

end BSV2.RAM.Main.Job
