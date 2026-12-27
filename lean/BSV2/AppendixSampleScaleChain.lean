import BSV2.AppendixScaleChainBudget
import BSV2.AppendixSampleAxisScale

/-! Generate two distinct paired ledgers, a full and a compact deck,
then compare an interleaved chain against direct scalar row formulas. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine
open BSV2.Appendix.Gen.Emit
open Scale.Axis
open Scale.Compact (projectRegs projectTime)
open Scale.Compact.Chain (activeWalk manyWalkRegs)

def matchWord (mode i x : ℕ) :=
  if x=(i+mode)%2 then 2-x else 0

def chainRelated (dims enabled : Array ℕ) (mode x y : ℕ) :=
  (List.range dims.size).all fun i =>
    let a := targetDigit dims x i
    let b := targetDigit dims y i
    a == b || (enabled[i]! != 0 && matchWord mode i a == b+1)

def directStage (b : ℕ) (P dims enabled : Array ℕ) (rev : Bool) (stage : ℕ)
    (Y : ℕ → ℕ → ℕ) (x j : ℕ) : ℕ := Id.run do
  if stage=0 then
    if !rev then
      let c := scaleFactor b P dims enabled x
      return referenceScale b P false (fun v => c[v]!) (Y (scaleSource dims enabled x)) j
    let mut val := 0
    for i in [:dims.toList.prod] do
      if scaleSource dims enabled i=x then
        let c := scaleFactor b P dims enabled i
        val := val+referenceScale b P true (fun v => c[v]!) (Y i) j
    return val%b
  else
    return ((List.range dims.toList.prod).foldl (fun val y =>
      if (if rev then chainRelated dims enabled (stage-1) y x
          else chainRelated dims enabled (stage-1) x y)
      then val+Y y j else val) 0)%b

def chainReference (b L k : ℕ) (P dims enabled : Array ℕ) (rev : Bool)
    (group x j lane : ℕ) :=
  let stages := [0,1,0,2]
  ((if rev then stages.reverse else stages).foldl
    (fun y i => directStage b P dims enabled rev i y)
    (fun x j => scaleValue b L k group x j lane)) x j

def runMixedChain (b l L k : ℕ) (P : Array ℕ) (empty rev : Bool) : IO Unit := do
  let dims := #[2,3,2]
  let enabled := #[1,0,1]
  let G := dims.size
  let N := dims.toList.prod
  let F := 4
  let U := P.size
  let chosen : Array ℕ := ((List.range N).filter fun i => !empty && targetDigit dims i 1 != 1).toArray
  let V := chosen.size
  let d := 11
  let a := d+U
  let r := a+U
  let u := r+G
  let q := u+G*F
  let g := q+G*F*U
  let mask := g+G
  let raw₀ := mask+N
  let raw₁ := raw₀+G*F
  let book₀ := raw₁+G*F+1
  let led₀ := book₀+Grid.Clock.extent G F
  let book₁ := led₀+Grid.reserved N
  let led₁ := book₁+Grid.Clock.extent G F
  let ranks := led₁+Grid.reserved N
  let fullT := ranks+Grid.Moves.mapSize N
  let fullP := fullT+N
  let axisTemp := fullP+N*U
  let compactT := axisTemp+room U+1
  let compactP := compactT+V
  let directory := compactP+V*U+1
  let data := directory+4*3+1
  let z := data+k*V*U+1
  let f := z+U*V
  let cap := max (f+V+N) (z+Scale.area V U)
  let B := 2^32+2^(b*L)+cap
  let sent := B+13
  let s : Mem := fun _ => sent
  let blank : Mem := fun i =>
    if d ≤ i ∧ i < a then P[i-d]! else if r ≤ i ∧ i < u then dims[i-r]!
    else if u ≤ i ∧ i < q then
      let ax := (i-u)/F
      let x := (i-u)%F
      if x < dims[ax]! then sourceDigit dims ax x else sent
    else if q ≤ i ∧ i < g then
      let ax := (i-q)/(F*U)
      let x := (i-q)/U%F
      if x < dims[ax]! then axisValue b ax x ((i-q)%U) else sent
    else if g ≤ i ∧ i < mask then enabled[i-g]!
    else if mask ≤ i ∧ i < raw₀ then (chosen.contains (i-mask)).toNat
    else if raw₀ ≤ i ∧ i < book₀-1 then
      let mode := (i-raw₀)/(G*F)
      let ax := (i-raw₀)/F%G
      let x := (i-raw₀)%F
      if x < dims[ax]! then matchWord mode ax x else sent
    else sent
  let initial ← check B (inverseTime U) ((inverseSeries b).eval blank (frame s [U,d,a]))
  let first ← check B (Grid.Clock.bookTime G F)
    (Grid.Clock.book.eval initial (Grid.Clock.bookRegs s G r raw₀ F book₀))
  let first ← check B (Grid.prepareTime N G) (Grid.prepare.eval first
    (Grid.prepareRegs s book₀ g G mask led₀ N))
  let second ← check B (Grid.Clock.bookTime G F)
    (Grid.Clock.book.eval first (Grid.Clock.bookRegs s G r raw₁ F book₁))
  let second ← check B (Grid.prepareTime N G) (Grid.prepare.eval second
    (Grid.prepareRegs s book₁ g G mask led₁ N))
  let mapped ← check B (Grid.Moves.mapTime N)
    (Grid.Moves.mapCode.eval second (Grid.Moves.mapRegs s mask ranks N))
  let axis ← check B (buildTime b G U N)
    ((build b l).eval mapped (deckRegs s U G F r u q g a d fullT fullP axisTemp N))
  let deck ← check B (projectTime U V)
    (Scale.Compact.project.eval axis (projectRegs s U V ranks (Grid.Moves.inverseAt ranks N)
      fullT fullP compactT compactP))
  for i in [:V] do
    let x := chosen[i]!
    let y := scaleSource dims enabled x
    let expected := ((chosen.toList.filter (·<y)).length)
    unless chosen.contains y && deck (compactT+i) == expected do
      throw <| IO.userError s!"wrong compact source at {i}"
    let coeff := scaleFactor b P dims enabled x
    for j in [:U] do
      unless deck (compactP+i*U+j) = coeff[j]! do
        throw <| IO.userError s!"wrong compact coefficient at {i},{j}"
  let descriptors := #[0,compactT,compactP,1,led₀,0,0,compactT,compactP,1,led₁,0]
  let input : Mem := fun i =>
    if directory ≤ i ∧ i < directory+descriptors.size then descriptors[i-directory]!
    else if data ≤ i ∧ i < data+k*V*U then
      let off := i-data
      word L (scaleValue b L k (off/(V*U)) chosen[off/U%V]! (off%U))
    else deck i
  let plan := Bank.standard b 0 G
  let capMono := 80+V*(Scale.factor b U*U)
  let capShear := 118+173*U*V+U*V*((List.range (G+1)).map plan.unitTime).sum
  let bound := if V=0 then 3 else 5+k*(36+2*capMono+2*capShear)
  let trace := (activeWalk b l plan.driver).eval input
    (manyWalkRegs s U V L a d plan.base directory 4 data z f rev k)
  let output ← check B bound trace
  for group in [:k] do
    for i in [:V] do
      let x := chosen[i]!
      for j in [:U] do
        let want := word L (chainReference b L k P dims enabled rev group x j)
        unless output (data+group*V*U+i*U+j) == want do
          throw <| IO.userError s!"wrong mixed result b={b} group={group} site={x} coord={j}"
  for i in [d:data] do
    unless output i == input i do
      throw <| IO.userError s!"modified installed table at {i}"
  for i in [0,d-1,z-1,cap] do
    unless output i == sent do throw <| IO.userError s!"modified sentinel at {i}"
  IO.println s!"b={b} U={U} V={V} L={L} k={k} transpose={rev} ticks={trace.ticks} peak={trace.peak} ok"

def mixedChainChecks : IO Unit := do
  for rev in [false,true] do
    runMixedChain 3 2 3 2 #[1,2] false rev
    runMixedChain 2 3 5 1 #[1] false rev
  runMixedChain 2 3 2 0 #[1] false true
  runMixedChain 2 3 2 2 #[1] true false

end BSV2.Appendix.Product.Sample
