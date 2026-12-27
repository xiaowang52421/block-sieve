import BSV2.LunaSectionGridSheetReconstruction
import BSV2.LunaSectionGridSheetScanPair
import BSV2.LunaSectionGridSheetSymbols

/-! The three stages of the sheet are adjoints over the base ring. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

namespace AtScale

theorem send_pair (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (Y : Expanded z v) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (ravel (e.sendRows D)) (ravel Y) g l =
      blockPair D (e.receive Y) g l := by
  rw [pair_sites,pair_sites]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ∈ rowsAt z v β i
  · simp only [send_at,receive_at,hx,↓reduceIte,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun c _ => by ring
  simp only [send_at,receive_at,hx,↓reduceIte,zero_mul,mul_zero,sum_const_zero]

end AtScale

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
end
end BSV2.RAM.GridRun.Job.WideJob