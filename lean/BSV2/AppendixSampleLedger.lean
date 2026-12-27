import BSV2.AppendixSampleDispatch
import BSV2.AppendixGridAmortized

/-!
A physical 2×3×2 grid with two reversed pair orientations, one
singleton and an inactive axis. The expected compact locations are
listed independently in address order.
-/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit

def axisBase := source+5
def switches := source+18
def mask := source+25
def dest := source+100

def overlay (m : Mem) (a : ℕ) (words : Array ℕ) : IO Mem :=
  return fun i => if a ≤ i then
    if h : i-a < words.size then words[i-a] else m i
    else m i

def exampleAxes (m : Mem) : IO Mem := do
  let m ← overlay m axisBase #[2,1,source+40,3,2,source+50,2,6,source+60]
  let m ← overlay m switches #[1,1,0]
  let m ← overlay m mask #[1,1,1,1,1,1,0,0,1,1,0,0]
  let m ← overlay m (source+40) #[1,1,1,1,1,0]
  let m ← overlay m (source+50) #[2,1,1,1,0,0,2,1,0]
  overlay m (source+60) #[0,1,0,0,1,1]

def verifyArray (m : Mem) (a : ℕ) (words : Array ℕ) : IO Unit := do
  for h : i in [:words.size] do
    let v := m (a+i)
    unless v == words[i] do
      throw <| IO.userError s!"word {a+i} = {v}, expected {words[i]}"

def generatedExample (base : Mem) : IO Mem := do
  let m ← exampleAxes base
  let s := Grid.prepareRegs (fun _ => 90) axisBase switches 3 mask dest 12
  let y := Grid.prepare.eval m s
  checkTrace "prepare" y (Grid.prepareTime 12 3)
  verifyArray y.out dest #[12,8,3]
  verifyArray y.out (Grid.routeAt dest) #[5,4,1,0,3,2,7,6]
  verifyArray y.out (Grid.widthAt dest 12) #[1,2,1]
  verifyArray y.out (Grid.offsetAt dest 12) #[0,2,6]
  for i in [axisBase,switches,mask,dest-1,dest+Grid.reserved 12] do
    unless y.out i == m i do throw <| IO.userError s!"unexpected write at {i}"
  IO.println s!"grid 2×3×2 V=8 M=3 ticks={y.ticks}/{Grid.prepareTime 12 3} peak={y.peak} ok"
  let words := (Array.range (Grid.storage 12)).map (fun i => y.out (dest+i))
  overlay base dest words

def ledgerChecks : IO Unit := do
  let _ ← generatedExample (fun _ => 109)
  let m ← exampleAxes (fun _ => 117)
  let m ← overlay m mask (Array.replicate 12 0)
  let s := Grid.prepareRegs (fun _ => 90) axisBase switches 3 mask dest 12
  let y := Grid.prepare.eval m s
  checkTrace "empty selection" y (Grid.prepareTime 12 3)
  verifyArray y.out dest #[12,0,0]
  let m ← overlay (fun _ => 119) mask #[1]
  let s := Grid.prepareRegs (fun _ => 90) axisBase switches 0 mask dest 1
  let z := Grid.prepare.eval m s
  checkTrace "zero axes" z (Grid.prepareTime 1 0)
  verifyArray z.out dest #[1,1,1,0,0,0]
  IO.println "empty selection and zero axes ok"

end BSV2.Appendix.Gen.Sample
