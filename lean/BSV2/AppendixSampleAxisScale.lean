import BSV2.AppendixScaleAxisCycle
import BSV2.AppendixSampleExtension

/-! Verify physical source numbers, raw coefficients and every packed
output independently by direct mixed-radix arithmetic and long division. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine
open Scale (manyTime)
open Scale.Axis

def sampleStride (dims : Array ℕ) (i : ℕ) := (dims.extract 0 i).toList.prod
def targetDigit (dims : Array ℕ) (x i : ℕ) := x / sampleStride dims i % dims[i]!
def sourceDigit (dims : Array ℕ) (i x : ℕ) := (x+i+1)%dims[i]!
def axisValue (b i x j : ℕ) := (1+2*i+x*(j+1)+j*j+i*j)%b

def scaleSource (dims enabled : Array ℕ) (x : ℕ) : ℕ :=
  ((List.range dims.size).map fun i =>
    (if enabled[i]! = 0 then targetDigit dims x i else sourceDigit dims i (targetDigit dims x i)) *
      sampleStride dims i).sum

def scaleFactor (b : ℕ) (P dims enabled : Array ℕ) (x : ℕ) : Array ℕ := Id.run do
  let mut res := Array.ofFn (fun j : Fin P.size => if j.val=0 then 1 else 0)
  for i in [:dims.size] do
    if enabled[i]! != 0 then
      res := reduced b P (axisValue b i (targetDigit dims x i)) (fun j => res[j]!)
  return res

def scaleValue (b L k group x j lane : ℕ) :=
  if group+1=k ∧ lane+1=L then 0 else
    (2+x+5*j+3*lane+group+x*j+lane*group+lane*x)%b

def scaleReference (b L k : ℕ) (P dims enabled : Array ℕ)
    (rev : Bool) (group x j lane : ℕ) : ℕ := Id.run do
  let data (row col : ℕ) := scaleValue b L k group row col lane
  if !rev then
    let coeff := scaleFactor b P dims enabled x
    return referenceScale b P false (fun i => coeff[i]!) (data (scaleSource dims enabled x)) j
  let mut y := 0
  for i in [:dims.toList.prod] do
    if scaleSource dims enabled i = x then
      let coeff := scaleFactor b P dims enabled i
      y := y+referenceScale b P true (fun d => coeff[d]!) (data i) j
  return y%b

def runAxisScale (b l L k : ℕ) (P dims enabled : Array ℕ) (rev : Bool) : IO Unit := do
  let U := P.size
  let G := dims.size
  let N := dims.toList.prod
  let F := 4
  unless 1 < b ∧ 0 < L ∧ 0 < U ∧ G=enabled.size ∧ (l=2 ∨ l=3) ∧ Nat.Coprime b l ∧
    P.all (·<b) ∧ dims.all (·≤F) do
    throw <| IO.userError "invalid scaling test parameters"
  let d := 11
  let a := d+U
  let r := a+U
  let u := r+G
  let q := u+G*F
  let g := q+G*F*U
  let t := g+G+1
  let p := t+N+1
  let h := p+N*U+1
  let o := h+room U+1
  let z := o+k*N*U+1
  let cap := z+Scale.area N U
  let B := 2^32+2^(b*L)+cap
  let sent := B+13
  let s : Mem := fun _ => sent
  let blank : Mem := fun i => if d ≤ i ∧ i < a then P[i-d]! else sent
  let y := (inverseSeries b).eval blank (frame s [U,d,a])
  let setup ← check B (inverseTime U) y
  let input : Mem := fun atWord =>
    if r ≤ atWord ∧ atWord < u then dims[atWord-r]!
    else if u ≤ atWord ∧ atWord < q then
      let i := (atWord-u)/F
      let x := (atWord-u)%F
      if x < dims[i]! then sourceDigit dims i x else sent
    else if q ≤ atWord ∧ atWord < g then
      let i := (atWord-q)/(F*U)
      let x := (atWord-q)/U%F
      if x < dims[i]! then axisValue b i x ((atWord-q)%U) else sent
    else if g ≤ atWord ∧ atWord < g+G then enabled[atWord-g]!
    else if o ≤ atWord ∧ atWord < o+k*N*U then
      word L (scaleValue b L k ((atWord-o)/(N*U)) ((atWord-o)/U%N) ((atWord-o)%U))
    else setup atWord
  let y := (cycle b l).eval input (cycleRegs s U G F r u q g a d t p h N L o z rev k)
  let bound := 48+buildTime b G U N+manyTime b N U k
  let output ← check B bound y
  for i in [:N] do
    unless output (t+i) = scaleSource dims enabled i do
      throw <| IO.userError s!"incorrect published source at {i}"
    let coeff := scaleFactor b P dims enabled i
    for j in [:U] do
      unless output (p+i*U+j) = coeff[j]! do
        throw <| IO.userError s!"incorrect published coefficient at {i},{j}"
  for i in [:k] do
    for x in [:N] do
      for j in [:U] do
        let expect := word L (scaleReference b L k P dims enabled rev i x j)
        unless output (o+i*(N*U)+x*U+j) = expect do
          throw <| IO.userError s!"incorrect scaled output at {i},{x},{j}"
  for i in [0,d-1,t-1,p-1,h-1,o-1,z-1,cap] do
    unless output i = sent do
      throw <| IO.userError s!"sentinel overwritten at {i}"
  for i in [d:t] do
    unless output i = input i do
      throw <| IO.userError s!"input table modified at {i}"
  IO.println s!"b={b} rank={U} grid={dims} groups={k} lanes={L} transpose={rev} ticks={y.ticks}/{bound} peak={y.peak} ok"

def axisScaleChecks : IO Unit := do
  for rev in [false,true] do
    runAxisScale 3 2 3 2 #[1,2] #[2,3] #[6,1] rev
    runAxisScale 2 3 5 1 #[1] #[2,2,2] #[0,2,1] rev
  runAxisScale 4 3 2 0 #[3,1] #[2,1] #[1,0] false
  runAxisScale 2 3 2 2 #[1] #[] #[] false
  runAxisScale 2 3 2 2 #[1] #[2,0] #[1,0] true

end BSV2.Appendix.Product.Sample
