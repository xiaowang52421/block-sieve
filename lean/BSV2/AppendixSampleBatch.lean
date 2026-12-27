import BSV2.AppendixSampleSweep
import BSV2.AppendixGridClockBatchPeak

/-! The scalar reference is independent of the packed widths and
test driver. The microgrid has two positions and opposite orientations
for the score and the shear, so a packing error can change both rows. -/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit
namespace Raw
open Grid.Clock

def series (k L e : ℕ) (value : ℕ → ℕ → ℕ → ℕ) :=
  ((List.range ((k+L-1)/L)).flatMap fun i =>
    let w := min (k-i*L) L
    (wordsFor [0,1] e w (fun j lane x => value j (i*L+lane) x)).toList).toArray

def reference (l : ℕ) (p : Bool) (j lane x : ℕ) :=
  if l=0 ∧ x=0 then ((entry j lane 0)+(if p then 0 else entry j lane 1))%3 else 0

def checkBatch (tag : String) (D : Bank.Driver) (cost : ℕ → ℕ) (m : Mem)
    (l e k L : ℕ) (p : Bool) : IO Unit := do
  let u := dataStart out 2 1 stride+5
  let input := series k L e entry
  let z := u+input.size+3
  let m ← overlay m u input
  let regs := manyRegs (fun _ => 143) sizes scoreRows playRows stride out 1 1 0 l e L start u z p k
  let y := (shared D).eval m regs
  let v := if l=0 then 1 else 0
  let front := 7+20+e*(74+34*2+cost 1+156+2*38+52)
  let rear := if l=0 then 7+20+e*(74+34+cost 0+156+38+52) else 8
  let pack := 39+78+22*e*v+29*e*2+front+rear
  let bound := setupSweepTime 2 1 stride+315+(k+L-1)/L*pack
  checkTrace tag y bound
  verifyArray y.out u (series k L e (reference l p))
  verifyArray y.out (firstAt out 2 1 stride) #[2,2,1]
  verifyArray y.out (ledgerAt out 2 1 stride) #[2,v,v]
  for i in [start,start+1,location 0,location 1,location 2,sizes,scoreRows,playRows,
      out-1,u-1,z-1,z+e*2+500] do
    unless y.out i == m i do throw <| IO.userError s!"{tag}, unexpected write at {i}"
  IO.println s!"{tag} ell={l} e={e} k={k} L={L} transpose={p} ticks={y.ticks}/{bound} peak={y.peak} ok"

def batchChecks : IO Unit := do
  let m ← setupMemory (← pages)
  let test := checkBatch "classic" (Bank.simple 3) (fun k => 10+Cube.time 3 k) m
  for p in [false,true] do
    test 0 2 0 4 p
    test 0 2 1 4 p
    test 0 2 10 4 p
    test 0 2 12 4 p
    test 1 2 7 5 p
    checkBatch "rapid" (Bank.rapid q) (fun k => Bank.runTime 3 k (table k).count) m
      0 1 3 2 p

end Raw
end BSV2.Appendix.Gen.Sample
