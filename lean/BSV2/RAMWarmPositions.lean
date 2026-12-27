import BSV2.RAMWarmReturn
import BSV2.AppendixScaleFactorySliceWhole

/-! An adjacent pair of direction tables, one axis-count cell and a movable
private workspace, all above the bitmap. -/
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

open Slice

def tableAt (z : WideJob p d b) := block z.val.n 13+z.val.P.N
def countAt (z : WideJob p d b) := tableAt z + (z.val.P.N + z.val.P.N)
def baseAt (z : WideJob p d b) := countAt z + 1
def boardPos (c : ℕ) (z : WideJob p d b) := boardAt z.val.n c (baseAt z)
def arrayPos (c : ℕ) (z : WideJob p d b) := Slice.dataAt z.val.n c (baseAt z)

theorem tables : Frozen (frame p d b) (fun x => block x.n 13 + x.P.N) :=
  (gapAt 13).add shape.cols

theorem cell : Frozen (frame p d b) (fun x => block x.n 13 + x.P.N + (x.P.N+x.P.N)) :=
  tables.add (shape.cols.add shape.cols)

theorem origin : Frozen (frame p d b) (fun x => block x.n 13 + x.P.N + (x.P.N+x.P.N)+1) :=
  cell.add (.const 1)

theorem above (z : WideJob p d b) : tableAt z ≤ countAt z := Nat.le_add_right ..

theorem split (c : ℕ) (z : WideJob p d b) :
    baseAt z ≤ boardPos c z ∧ boardPos c z ≤ arrayPos c z :=
  ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem usable (c : ℕ) (z : WideJob p d b) : safe z (tableAt z) (arrayPos c z) := by
  refine ⟨le_rfl,?_⟩
  rw [number]
  exact (Nat.le_succ (countAt z)).trans ((split c z).1.trans (split c z).2)

theorem input_size : Frozen (frame p d b) (fun x => x.n) :=
  .reg 4 size (fun _ => rfl)

theorem board_fast (c : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => boardPos c (u y)) := by
  intro Y Δ g v
  exact (origin (t.trans v)).add (powQuick ((input_size (t.trans v)).add (.const 2)) _)

theorem array_fast (c : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => arrayPos c (u y)) := by
  intro Y Δ g v
  exact (board_fast (u:=u) c t v).add (powQuick ((input_size (t.trans v)).add (.const 2)) _)

end WideJob
end

end BSV2.RAM.Main.Job
