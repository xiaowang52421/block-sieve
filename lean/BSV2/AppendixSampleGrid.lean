import BSV2.AppendixSampleLedger
import BSV2.AppendixGridLaunch

/-! Independent truth table on the physical 2×3×2 grid. Neither the
stored permutation nor the block sizes are used to compute outputs. -/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit

def activeAddresses : List ℕ := [0,1,2,3,4,5,8,9]

def relation (x y : ℕ) : Bool :=
  x/6 == y/6 && y%2 ≤ x%2 && (x/2%3 == y/2%3 || (x/2%3 == 2 && y/2%3 == 0))

def entry (j l x : ℕ) := data (j+l) (x+5*j)

def directGrid (p : Bool) (j l x : ℕ) :=
  (activeAddresses.foldl (fun r y =>
    if (if p then relation y x else relation x y) then r + entry j l y else r) 0)%3

def sampleGridWords (e L : ℕ) (value : ℕ → ℕ → ℕ → ℕ) : Array ℕ :=
  ((List.range e).flatMap fun j => activeAddresses.map (fun x =>
    ((List.range L).map (fun l => 2^(value j l x*L+l))).sum)).toArray

def replayGrid (tag : String) (D : Bank.Driver) (cost : ℕ → ℕ) (m : Mem)
    (e L : ℕ) (p : Bool) : IO Unit := do
  let u := dest+Grid.storage 12+5
  let a := u+e*8+3
  let m ← overlay m u (sampleGridWords e L entry)
  let regs := Grid.runRegs (fun _ => 197) e L start dest u a p
  let y := (Grid.active D).eval m regs
  let jobs := ([1,2,1].map fun k => cost k + 156 + 2^k*38 + 52).sum
  let bound := if e=0 then 8 else 7+20+e*(74+34*8+jobs)
  checkTrace tag y bound
  verifyArray y.out u (sampleGridWords e L (directGrid p))
  for i in [start,start+1,location 0,location 1,location 2,a-1,a+300] ++
      (List.range (u-dest+1)).map (fun i => dest-1+i) do
    unless y.out i == m i do throw <| IO.userError s!"{tag}, unexpected write at {i}"
  IO.println s!"{tag} e={e} L={L} transpose={p} ticks={y.ticks}/{bound} peak={y.peak} ok"

def gridChecks : IO Unit := do
  let m ← generatedExample (← pages)
  for p in [false,true] do
    replayGrid "classic" (Bank.simple 3) (fun k => 10+Cube.time 3 k) m 2 7 p
    replayGrid "rapid" (Bank.rapid q) (fun k => Bank.runTime 3 k (table k).count) m 1 1 p
  replayGrid "zero rank" (Bank.simple 3) (fun k => 10+Cube.time 3 k) m 0 3 true
  let w ← overlay m dest #[12,0,0]
  let y := (Grid.active (Bank.rapid q)).eval w
    (Grid.runRegs (fun _ => 197) 100 4 start dest (dest+41) (dest+41) false)
  checkTrace "empty selection" y 8
  unless y.out (dest+41) == w (dest+41) do throw <| IO.userError "nonempty writes"
  IO.println s!"empty selection ticks={y.ticks}/8 peak={y.peak} ok"

end BSV2.Appendix.Gen.Sample
