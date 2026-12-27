import BSV2.AppendixSampleCheck
import BSV2.AppendixCubeCoefficients

/-! Both drivers run the same variable-width descriptors, including
a singleton, a transposed in-place job, and a one-lane tail. -/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit

def sampleJobs : List (Bank.Job 3) :=
  [⟨0,7,source+41,source+41,false,fun _ i => (data i.val 0 : R)⟩,
   ⟨2,4,source+43,source+43,true,fun x i => (data i.val (cubeCode 2 x).val : R)⟩,
   ⟨1,1,source+51,source+53,false,fun x i => (data i.val (cubeCode 1 x).val : R)⟩]

def scratch := source+70

def sampleRAM (p : Mem) : IO Mem := do
  let mut m := p
  for (j,J) in sampleJobs.zipIdx.map Prod.swap do
    for h in List.finRange 5 do m := RAM.write m (source+5*j+h.val) (J.field h)
    for y in List.finRange (2^J.k) do
      m := RAM.write m (J.src+y.val) (Planes.encode (J.data ((cubeCode J.k).symm y)))
  return m

def checkOutput (J : Bank.Job 3) (w : Mem) : IO Unit := do
  let entry := if J.reverse then fun i j => upperEntry j i else upperEntry
  for i in [:2^J.k] do
    let v (l : ℕ) := directValue J.k entry (data l) i
    let want := ((List.range J.L).map (fun l => 2^(v l*J.L+l))).sum
    unless w (J.dst+i) == want do
      throw <| IO.userError s!"job k={J.k} L={J.L} reverse={J.reverse} at {i}"

def compareDispatch (tag : String) (D : Bank.Driver) (cost : ℕ → ℕ) (m : Mem) : IO Unit := do
  let regs := Bank.listRegs (fun _ => 137) sampleJobs.length source scratch start
  let y := D.dispatch.eval m regs
  let bound := 3+(sampleJobs.map fun J => cost J.k + 156 + 2^J.k*38 + 52).sum
  checkTrace tag y bound
  for J in sampleJobs do checkOutput J y.out
  for a in [start,start+1,location 0,location 1,location 2,scratch-1,scratch+300] do
    unless y.out a == m a do throw <| IO.userError s!"{tag}, modified header or padding {a}"
  for i in [:scratch-source] do
    let a := source+i
    unless sampleJobs.any (fun J => J.dst ≤ a && a < J.dst+2^J.k) do
      unless y.out a == m a do throw <| IO.userError s!"{tag}, overwritten {a}"
  IO.println s!"{tag} jobs={sampleJobs.length} ticks={y.ticks}/{bound} peak={y.peak} ok"

def dispatchChecks : IO Unit := do
  let m ← sampleRAM (← pages)
  compareDispatch "classic" (Bank.simple 3) (fun k => 10+Cube.time 3 k) m
  compareDispatch "rapid" (Bank.rapid q) (fun k => Bank.runTime 3 k (table k).count) m

end BSV2.Appendix.Gen.Sample
