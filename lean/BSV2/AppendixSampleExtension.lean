import BSV2.AppendixProductConstant
import BSV2.AppendixSampleProduct

/-! The reference uses ordinary convolution and explicit long division.
For the transpose it forms the columns by multiplying by unit vectors. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine

def reduced (b : ℕ) (P : Array ℕ) (x y : ℕ → ℕ) : Array ℕ := Id.run do
  let u := P.size
  let mut z := Array.ofFn (fun j : Fin (2*u) =>
    ((List.range u).foldl (fun t k =>
      if k≤j.val ∧ j.val-k<u then t+x k*y (j.val-k) else t) 0)%b)
  for i in [:u] do
    let r := u-1-i
    let c := z[u+r]!
    for j in [:u] do
      z := z.set! (r+j) ((z[r+j]!+b-c*P[j]!%b)%b)
  return z.extract 0 u

def referenceScale (b : ℕ) (P : Array ℕ) (rev : Bool) (x y : ℕ → ℕ) (j : ℕ) :=
  if rev then
    let col := reduced b P x (fun i => if i=j then 1 else 0)
    ((List.range P.size).foldl (fun v i => v+col[i]!*y i) 0)%b
  else (reduced b P x y)[j]!

def runExtension (b l L : ℕ) (P : Array ℕ) : IO Unit := do
  let U := P.size
  unless 1<b ∧ 0<L ∧ 0<U ∧ (l=2 ∨ l=3) ∧ Nat.Coprime b l ∧ P.all (·<b) do
    throw <| IO.userError "invalid extension parameters"
  let d := 17
  let a := d+U
  let p := a+U
  let t := p+U
  let h := t+U+1
  let B := 2^32+2^(b*L)+h+constSize U
  let outside := B+13
  let s : Mem := fun _ => outside
  let blank : Mem := fun j => if d≤j ∧ j<d+U then P[j-d]! else outside
  let y := (inverseSeries b).eval blank (frame s [U,d,a])
  let setup ← check B (inverseTime U) y
  for raw in [false,true] do
    let fst (i lane : ℕ) := values b U 2 3 i (if raw then 1 else lane)
    let snd (i lane : ℕ) := values b U 3 2 i lane
    let input : Mem := fun j =>
      if p≤j ∧ j<p+U then
        if raw then fst (j-p) 1 else word L (fst (j-p))
      else if t≤j ∧ j<t+U then word L (snd (j-t))
      else setup j
    for rev in [false,true] do
      let cmd := if raw then constantCode b l else extension b l
      let bound := if raw then constTime b U else extTime b U
      let src := if raw then h+U else h
      let size := if raw then constSize U else extSize U
      let x := cmd.eval input (extRegs s L U a d p t h rev)
      let v ← check B bound x
      for j in [:U] do
        let expect := word L (fun lane =>
          referenceScale b P rev (fun i => fst i lane) (fun i => snd i lane) j)
        unless v (src+j) == expect do
          throw <| IO.userError s!"wrong scale at b={b} raw={raw} rev={rev} col={j}"
      for i in [d-1,h-1,h+size] do
        unless v i == outside do throw <| IO.userError s!"unexpected write {i}"
      for i in [d:t+U] do
        unless v i == input i do throw <| IO.userError s!"input modified at {i}"
      IO.println s!"b={b} L={L} U={U} raw={raw} rev={rev} setup={y.ticks} ticks={x.ticks} peak={x.peak} ok"

def extensionChecks : IO Unit := do
  runExtension 2 3 7 #[1]
  runExtension 3 2 4 #[1,1,2]
  runExtension 4 3 3 #[2,0,3,1]
  runExtension 9 2 2 #[4,6,0,8,2]

end BSV2.Appendix.Product.Sample
