import BSV2.AppendixSampleClock
import BSV2.AppendixGridClockPeak

/-! End-to-end scan checks on dense physical words. The reference
evaluates the entire 12 by 12 product directly and masks only its
output rows. The transposed case uses the same fractional tail. -/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit
namespace Raw
open Grid.Clock

def origins (enabled : ℕ → Bool) (x : ℕ) : Bool :=
  (List.range 3).all fun i =>
    !(enabled i) || (if i=0 then letter x i == 0 else letter x i != 0)

def widthOf (enabled : ℕ → Bool) (x : ℕ) :=
  ((List.range 3).filter (fun i => enabled i && !(i == 1 && letter x i == 1))).length

def directTime (cost : ℕ → ℕ) (enabled : ℕ → Bool) (e : ℕ) (sites : List ℕ) :=
  let jobs := (sites.filter (origins enabled)).map (fun x =>
    let k := widthOf enabled x
    cost k + 156 + 2^k*38 + 52)
  if e=0 ∨ sites.length=0 then 8 else 7+20+e*(74+34*sites.length+jobs.sum)

def denseResult (d j l : ℕ) (p : Bool) (k lane x : ℕ) :=
  if kept d j l x then
    ((List.range 12).foldl (fun t y =>
      if (if p then related 0 0 y x else related 0 0 x y) then t+entry k lane y else t) 0)%3
  else 0

def checkSweep (tag : String) (D : Bank.Driver) (cost : ℕ → ℕ) (m : Mem)
    (d j l e L : ℕ) (p : Bool) : IO Unit := do
  let N := 12
  let G := 3
  let all := List.range N
  let sites := all.filter (kept d j l)
  let u := dataStart out N G stride+5
  let z := u+e*N+3
  let m ← overlay m u (wordsFor all e L entry)
  let regs := runRegs (fun _ => 143) sizes scoreRows playRows stride out G d j l e L start u z p
  let y := (complete D).eval m regs
  let bound := overhead N G stride + 78+22*e*sites.length+29*e*N+
    directTime cost (onChunk d j) e all + directTime cost (fun i => !(onChunk d j i)) e sites
  checkTrace tag y bound
  verifyArray y.out u (wordsFor all e L (denseResult d j l p))
  verifyArray y.out (firstAt out N G stride)
    #[N,N,(all.filter (origins (onChunk d j))).length]
  let ranks := ((List.range (N+1)).map fun i => (sites.filter (· < i)).length).toArray
  verifyArray y.out (out+buildSize N G stride) ranks
  verifyArray y.out (out+buildSize N G stride+N+1) sites.toArray
  for i in [start,start+1,location 0,location 1,location 2,sizes,scoreRows,playRows,
      out-1,u-1,z-1,z+e*N+500] do
    unless y.out i == m i do throw <| IO.userError s!"{tag}, unexpected write at {i}"
  IO.println s!"{tag} d={d} j={j} ell={l} V={sites.length} e={e} L={L} transpose={p} ticks={y.ticks}/{bound} peak={y.peak} ok"

def sweepChecks : IO Unit := do
  let m ← setupMemory (← pages)
  let test := checkSweep "classic" (Bank.simple 3) (fun k => 10+Cube.time 3 k) m
  for p in [false,true] do
    test 1 0 0 2 7 p
    test 1 1 0 2 4 p
    test 1 2 0 2 3 p
    test 2 0 0 1 5 p
    test 3 0 0 1 7 p
    test 1 2 1 2 7 p
    checkSweep "rapid" (Bank.rapid q) (fun k => Bank.runTime 3 k (table k).count) m
      1 1 0 1 1 p

end Raw
end BSV2.Appendix.Gen.Sample
