import BSV2.AppendixProductVectors
import BSV2.AppendixSampleProduct

/-! Full entry-point tests with boundary aliases, and separate checks
of large active-level control arithmetic without allocating huge data. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine ShortCost

def runProduct (b l L Q U : ℕ) (same : Bool) : IO Unit := do
  unless 1<b ∧ 0<L ∧ 0<Q ∧ 0<U ∧ (l=2 ∨ l=3) ∧ Nat.Coprime b l do
    throw <| IO.userError "invalid product parameters"
  let h := 17
  let a := h
  let d := if same then a else h+Q*U
  let B := 2^32+2^(b*L)+h+storage Q U
  let outside := B+13
  let src (base tag j : ℕ) := word L (values b U tag ((j-base)/U) ((j-base)%U))
  let input : Mem := fun j =>
    if a≤j ∧ j<a+Q*U then src a 1 j else
    if d≤j ∧ j<d+Q*U then src d 2 j else outside
  let y := (multiply b l).eval input (regs (fun _ => outside) L Q U a d h)
  let bound := time b l Q U
  let v ← check B bound y
  for i in [:Q] do
    for j in [:(2*U)] do
      let expect := word L (fun lane =>
        ((List.range U).foldl (fun x k =>
          if k≤j ∧ j-k<U then
            x+values b U 1 i k lane * values b U (if same then 1 else 2) i (j-k) lane else x) 0)%b)
      unless v (h+i*(2*U)+j) == expect do
        throw <| IO.userError s!"wrong product at row {i}, column {j}"
  for i in [h-1,h+storage Q U] do
    unless v i == outside do throw <| IO.userError s!"unexpected write {i}"
  IO.println s!"b={b} L={L} Q={Q} U={U} square={same} ticks={y.ticks}/{bound} peak={y.peak} ok"

def control (l U : ℕ) : IO Unit := do
  let q := 5
  let B := storage q U + 2^32 + 144*U + 144
  let m : Mem := fun _ => B+1
  let s := frame m [q,U]
  for i in [0,1,2,3,4,bits U] do
    let x := (sizeAt l 1 (.lit i)).eval m s
    let y := (rowsAt l 0 1 (.lit i)).eval m s
    unless x.valid && y.valid && x.peak≤B && y.peak≤B &&
        x.ticks+y.ticks≤shapeTime U && x.out==size l U i && y.out==rows l q U i do
      throw <| IO.userError s!"invalid snapshot l={l} U={U} i={i}"
  IO.println s!"radix={l} bits={bits U} terminal size={size l U (bits U)}, rows={rows l q U (bits U)} ok"

def machineChecks : IO Unit := do
  runProduct 2 3 7 1 1 false
  runProduct 3 2 5 3 7 false
  runProduct 4 3 3 2 5 true
  runProduct 9 2 2 2 10 false
  control 2 (2^32-1)
  control 2 (2^32)
  control 3 (2^64+91)
  control 2 (2^147+343)

end BSV2.Appendix.Product.Sample
