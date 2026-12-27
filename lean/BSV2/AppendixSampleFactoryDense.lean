import BSV2.AppendixSampleFactory
import BSV2.AppendixScaleFactoryInPlace

/-! Full-grid differential tests. The source array has no compact input
or selected-size field. Check every site before and after sparse clearing. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine Gen.Emit
open Scale.Compact.Chain.Factory

private def positive (dims : Array ℕ) (neg : Bool) (x : ℕ) :=
  let y := targetDigit dims x 0
  let z := targetDigit dims x 1
  if neg then z == 1 && y != 1 else z == 0 && y != 0

private def seedDense (w : Board) (b L k F bad : ℕ) (dims P stages : Array ℕ) : Mem :=
  let G := dims.size
  let N := dims.toList.prod
  let U := P.size
  let d := w.ports
  let p := w.stop N U N
  let size := Scale.Compact.Chain.Factory.width G F U
  let lookup (mode j : ℕ) := if j%F < dims[j/F]! then matchWord mode (j/F) (j%F) else bad
  fun i =>
    if d.front ≤ i ∧ i < d.radix then P[i-d.front]!
    else if d.radix ≤ i ∧ i < w.reference then dims[i-d.radix]!
    else if w.reference ≤ i ∧ i < d.input then lookup 0 (i-w.reference)
    else if d.input ≤ i ∧ i < w.mirror then
      let off := i-d.input
      let stage := stages[off/size]!
      let j := off%size
      if j=0 then (stage != 0).toNat
      else if stage≠0 then
        if j≤G*F then lookup (stage-1) (j-1) else bad
      else if j≤G*F then
        let ax := (j-1)/F
        let x := (j-1)%F
        if x < dims[ax]! then sourceDigit dims ax x else bad
      else
        let q := j-1-G*F
        let ax := q/(F*U)
        let x := q/U%F
        if x < dims[ax]! then axisValue b ax x (q%U) else bad
    else if p ≤ i ∧ i < p+k*(U*N) then
      let q := i-p
      word L (scaleValue b L k (q/(U*N)) (q%N) (q/N%U))
    else bad

def runDenseFactory (b l L k ell : ℕ) (P stages : Array ℕ) (neg rev : Bool) : IO Unit := do
  let dims := #[3,2,3]
  let G := dims.size
  let N := dims.toList.prod
  let F := 4
  let U := P.size
  let a := 11
  let n := stages.size
  let w := board a G F N U n k
  let p := w.stop N U N
  let B := 2^(denseBits a b L G F N U n k N ell)-1
  let bad := B+103
  let s : Mem := fun _ => bad
  let plan := Bank.standard b 0 (Nat.log 2 N)
  let input := seedDense w b L k F bad dims P stages
  let enabled := #[0,0,1]
  let keep := fun x => ell == 0 && positive dims neg x
  let V := ((List.range N).filter keep).length
  let mono := 80+V*(Scale.factor b U*U)
  let shear := 118+173*U*V+U*V*((List.range (G+1)).map plan.unitTime).sum
  let bound := setup b G N U n+116+k*(36+76*(V*U)+n*max mono shear)
  let trace := (denseProgram b l plan.driver).eval input
    (w.startRegs (push s p) plan L G F N U n k 2 0 ell neg rev)
  let out ← check B bound trace
  unless out (w.ports.rank+N) == V do throw <| IO.userError "wrong selected count"
  let back := Grid.Moves.inverseAt w.ports.rank N
  let cleared := (Transit.move true true).eval out (Transit.regs s U V N p w.data back k L)
  let post ← check B (Transit.moveTime k V U) cleared
  for i in [:w.mirror] do
    unless out i == input i && post i == input i do throw <| IO.userError s!"raw input at {i}"
  for group in [:k] do
    for j in [:U] do
      for x in [:N] do
        let site := p+group*(U*N)+j*N+x
        let want := if keep x then
          word L (factoryReference b L k P dims enabled stages.toList rev group x j) else input site
        unless out site == want do
          throw <| IO.userError s!"dense mismatch group={group} x={x} coord={j}"
        unless post site == (if keep x then word L (fun _ => 0) else input site) do
          throw <| IO.userError s!"clear mismatch group={group} x={x} coord={j}"
  unless out (p+k*(U*N)) == bad && post (p+k*(U*N)) == bad do
    throw <| IO.userError "wrote beyond data"
  IO.println s!"dense b={b} U={U} V={V} n={n} k={k} neg={neg} rev={rev} ticks={trace.ticks} clear={cleared.ticks} peak={trace.peak} ok"

def denseFactoryChecks : IO Unit := do
  for neg in [false,true] do
    for rev in [false,true] do
      runDenseFactory 3 2 3 2 0 #[1,2] #[0,1,0,2] neg rev
      runDenseFactory 2 3 5 1 0 #[1] #[2,0,1] neg rev
  runDenseFactory 2 3 2 0 0 #[1] #[1,0] false true
  runDenseFactory 2 3 2 2 1 #[1] #[0,2] true false
  runDenseFactory 3 2 3 2 0 #[1,2] #[] true true

end BSV2.Appendix.Product.Sample
