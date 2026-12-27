import BSV2.AppendixProductLocal
import BSV2.AppendixSampleExtension

/-! Independent triple convolution using long division and scalar
basis-vector tests. The last lane includes explicit zero cases. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine

def freqValue (b Q L tag row col lane : ℕ) :=
  if lane+1=L ∧ tag=Q%3+1 then 0 else
    (5*row+7*col+tag*tag+lane*(col+tag)+tag*row*col+Q+row*row)%b

def localReference (b Q L : ℕ) (P : Array ℕ) (lane k j : ℕ) : ℕ := Id.run do
  let u := P.size
  let value (tag row col : ℕ) := freqValue b Q L tag row col lane
  let mut z := 0
  for i in [:Q] do
    for t in [:Q] do
      let xy := reduced b P (value 1 i) (value 2 t)
      let xyz := reduced b P (fun a => xy[a]!) (fun v => if v=j then 1 else 0)
      for r in [:u] do
        z := z+xyz[r]!*value 3 (k+i+t) r
  return z%b

def runLocal (b l L Q : ℕ) (P : Array ℕ) : IO Unit := do
  let U := P.size
  unless 1<b ∧ 0<L ∧ 0<U ∧ 0<Q ∧ (l=2 ∨ l=3) ∧ Nat.Coprime b l ∧ P.all (·<b) do
    throw <| IO.userError "invalid local parameters"
  let d := 11
  let a := d+U
  let p := a+U
  let t := p+Q*U
  let w := t+Q*U
  let h := w+4*Q*U
  let B := 2^32+2^(b*L)+h+Freq.space Q U
  let outside := B+13
  let s : Mem := fun _ => outside
  let blank : Mem := fun j => if d≤j ∧ j<d+U then P[j-d]! else outside
  let y := (inverseSeries b).eval blank (frame s [U,d,a])
  let setup ← check B (inverseTime U) y
  let src (base tag i : ℕ) := word L (freqValue b Q L tag ((i-base)/U) ((i-base)%U))
  let input : Mem := fun j =>
    if p≤j ∧ j<t then src p 1 j else if t≤j ∧ j<w then src t 2 j
    else if w≤j ∧ j<h then src w 3 j else setup j
  let x := (Freq.kernel b l).eval input (Freq.regs s L Q U a d p t w h)
  let v ← check B (Freq.ticks b Q U) x
  for k in [:Q] do
    for j in [:U] do
      let expect := word L (fun lane => localReference b Q L P lane k j)
      unless v (h+k*U+j) == expect do
        throw <| IO.userError s!"wrong local result at b={b} row={k} col={j}"
  for i in [d-1,h+Freq.space Q U] do
    unless v i == outside do throw <| IO.userError s!"unexpected write {i}"
  for i in [d:h] do
    unless v i == input i do throw <| IO.userError s!"input modified at {i}"
  IO.println s!"b={b} L={L} Q={Q} U={U} ticks={x.ticks} peak={x.peak} ok"

def localChecks : IO Unit := do
  runLocal 2 3 5 1 #[1]
  runLocal 3 2 3 2 #[2,2]
  runLocal 4 3 4 3 #[3,1]
  runLocal 9 2 2 1 #[2,6]

end BSV2.Appendix.Product.Sample
