import BSV2.RAMSheetScanPair
import BSV2.RAMSheetSymbols

/-! The two full three-stage compositions are exact adjoints at every group and lane. -/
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

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
variable {g : Fin v.groups} {l : Fin z.val.lanes}

def sweepOn (z : WideJob p d b) (v : Request) (adj : Bool) (Y : Expanded z v) :
    Expanded z v :=
  answers z {v.expand (aux z v) with adj:=adj} Y

namespace AtScale

def front (e : AtScale z v β i) (D : Blocks z v (blockCount z v β)) :=
  e.receive (sweepOn z v false (packets D))

def back (e : AtScale z v β i) (D : Blocks z v (blockCount z v β)) :=
  pullCode β (sweepOn z v true (e.sendRows D))

theorem dual (e : AtScale z v β i) (D Y : Blocks z v (blockCount z v β))
    (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (e.back D) Y g l = blockPair D (e.front Y) g l :=
  (pull_pair (sweepOn z v true (e.sendRows D)) Y g l).trans
    ((expanded_pair (e.sendRows D) (packets Y) g l).trans
      (e.send_pair D (sweepOn z v false (packets Y)) g l))

theorem front_lane (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (t : OutputAt z v β) (g : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (e.front D t) g l =
      Row.pick (targets z v β i) ((action z v).mulVec (Slice.lane (D t) g l)) := by
  let h : AtScale z {v with adj:=false} β i := ⟨e.valid,e.width⟩
  funext x
  simp only [Row.pick,targets,Coding.strip_mem]
  exact h.reconstructed rfl D t g x l

end AtScale

end WideJob
end

end BSV2.RAM.Main.Job
