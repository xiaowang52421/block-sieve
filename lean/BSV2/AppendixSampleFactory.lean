import BSV2.AppendixScaleFactoryBound
import BSV2.AppendixSampleScaleChain

/-! Differential test of the entire signed program. The scoring rows,
layer records and compact input are the only initialized arrays. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine Gen.Emit
open Scale.Compact.Chain.Factory

def factoryReference (b L k : ℕ) (P dims enabled : Array ℕ) (stages : List ℕ)
    (rev : Bool) (group x j lane : ℕ) :=
  ((if rev then stages.reverse else stages).foldl
    (fun y i => directStage b P dims enabled rev i y)
    (fun x j => scaleValue b L k group x j lane)) x j

def runFactory (b l L k ell : ℕ) (P : Array ℕ) (stages : Array ℕ) (neg rev : Bool) :
    IO Unit := do
  let dims := #[2,3,2]
  let enabled := #[1,0,1]
  let G := dims.size
  let N := dims.toList.prod
  let U := P.size
  let F := 4
  let n := stages.size
  let a := 11
  let w := board a G F N U n k
  let d := w.ports
  let W := Scale.Compact.Chain.Factory.width G F U
  let plan := Bank.standard b 0 (Nat.log 2 N)
  let B := fixedLimit a b L G F N U n k N ell
  let bad := B+89
  let chosen := ((List.range N).filter fun x =>
    ell == 0 && targetDigit dims x 1 == neg.toNat).toArray
  let V := chosen.size
  let row (mode off : ℕ) :=
    let i := off/F
    let x := off%F
    if x < dims[i]! then matchWord mode i x else bad
  let s : Mem := fun _ => bad
  let input : Mem := fun i =>
    if a ≤ i ∧ i < d.radix then P[i-a]!
    else if d.radix ≤ i ∧ i < w.reference then dims[i-d.radix]!
    else if w.reference ≤ i ∧ i < d.input then row 0 (i-w.reference)
    else if d.input ≤ i ∧ i < w.mirror then
      let off := i-d.input
      let stage := stages[off/W]!
      let j := off%W
      if j=0 then (stage != 0).toNat
      else if stage≠0 then
        if j ≤ G*F then row (stage-1) (j-1) else bad
      else if j ≤ G*F then
        let ax := (j-1)/F
        let x := (j-1)%F
        if x < dims[ax]! then sourceDigit dims ax x else bad
      else
        let q := j-1-G*F
        let ax := q/(F*U)
        let x := q/U%F
        if x < dims[ax]! then axisValue b ax x (q%U) else bad
    else if w.data ≤ i ∧ i < w.data+k*(V*U) then
      let o := i-w.data
      word L (scaleValue b L k (o/(V*U)) chosen[o/U%V]! (o%U))
    else bad
  let trace := (signedProgram b l plan.driver).eval input
    (w.startRegs s plan L G F N U n k 1 1 ell neg rev)
  let mono := 80+V*(Scale.factor b U*U)
  let shear := 118+173*U*V+U*V*((List.range (G+1)).map plan.unitTime).sum
  let bound := setup b G N U n+k*(36+n*max mono shear)
  let out ← check B bound trace
  for i in [:w.mirror] do
    unless out i == input i do throw <| IO.userError s!"source overwritten at {i}"
  for i in [:G] do
    unless out (d.gate+i) == enabled[i]! do throw <| IO.userError s!"gate at {i}"
    for x in [:F] do
      unless out (w.mirror+i*F+x) == row neg.toNat (i*F+x) do
        throw <| IO.userError s!"signed row at {i},{x}"
  for i in [:N] do
    unless out (d.mask+i) == (chosen.contains i).toNat do
      throw <| IO.userError s!"mask at {i}"
    unless out (d.rank+i) == (chosen.toList.filter (· < i)).length do
      throw <| IO.userError s!"rank at {i}"
  unless out (d.rank+N) == V do throw <| IO.userError "wrong measured cardinality"
  for i in [:V] do
    unless out (d.rank+N+1+i) == chosen[i]! do throw <| IO.userError s!"inverse rank at {i}"
  for i in [:n] do
    let addr := d.block G F N V U i+offset G F N U
    let entry := d.directory+i*3
    let tag := (stages[i]! != 0).toNat
    unless out entry == tag && out (entry+1) == addr &&
        out (entry+2) == (if tag=0 then addr+V else 0) do
      throw <| IO.userError s!"descriptor at {i}"
  for group in [:k] do
    for i in [:V] do
      let x := chosen[i]!
      for j in [:U] do
        let want := word L (factoryReference b L k P dims enabled stages.toList rev group x j)
        unless out (w.data+group*V*U+i*U+j) == want do
          throw <| IO.userError s!"result at group={group} site={x} coord={j}"
  for i in [w.data+k*(V*U):w.temp] do
    unless out i == bad do throw <| IO.userError s!"data padding at {i}"
  unless out (w.stop N U N) == bad do throw <| IO.userError "wrote beyond workspace"
  IO.println s!"b={b} U={U} V={V} n={n} k={k} neg={neg} rev={rev} ticks={trace.ticks} peak={trace.peak} ok"

def factoryChecks : IO Unit := do
  for neg in [false,true] do
    for rev in [false,true] do
      runFactory 3 2 3 2 0 #[1,2] #[0,1,0,2] neg rev
      runFactory 2 3 5 1 0 #[1] #[2,0,1] neg rev
  runFactory 2 3 2 0 0 #[1] #[1,0] true true
  runFactory 2 3 2 2 1 #[1] #[1,0] false false
  runFactory 3 2 3 2 0 #[1,2] #[] true false

end BSV2.Appendix.Product.Sample
