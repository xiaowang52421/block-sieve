import BSV2.AppendixProductLevelRun

/-! Small nonterminal levels, checked against direct coefficient
convolution. The reference bit positions are computed independently. -/
namespace BSV2.Appendix.Product.Sample
open RAM Machine

def values (b u tag i j lane : ℕ) :=
  (i+2*j+lane*lane+tag*(j+1)+i*lane+tag*lane+u)%b

def word (L : ℕ) (f : ℕ → ℕ) :=
  ((List.range L).map (fun i => 2^(f i*L+i))).sum

def reference (b u i j lane : ℕ) :=
  ((List.range u).foldl (fun z d =>
    if d≤j ∧ j-d<u then z+values b u 1 i d lane * values b u 2 i (j-d) lane else z) 0)%b

def check (B t : ℕ) (z : Trace Mem) : IO Mem := do
  unless z.valid && z.peak≤B && z.ticks≤t do
    throw <| IO.userError s!"invalid run, cost {z.ticks}/{t}, peak {z.peak}/{B}"
  return z.out

def runLevel (b L q u n c l w k inv : ℕ) : IO Unit := do
  unless (l=2 ∨ l=3) ∧ 1<b ∧ l*inv%b=1 ∧ 0<q ∧ 0<u ∧ 0<w ∧ 0<k ∧
      n=l^k ∧ c=(l-1)*(n/l) ∧ 2*(w-1)<c ∧ c≤2*w ∧ 2*((u-1)/w)<n do
    throw <| IO.userError "test parameters violate the short-product capacity"
  let N := q*n*c
  let span := max (q*(2*u)) (2*N)
  let left := 10
  let right := left+span+1
  let product := right+span+1
  let h := product+span+1
  let B := 2^(b*L)+h+(k+1)*N+100
  let src (base tag j : ℕ) :=
    word L (values b u tag ((j-base)/u) ((j-base)%u))
  let barrier := B+100
  let input : Mem := fun i =>
    if left ≤ i ∧ i<left+q*u then src left 1 i else
    if right ≤ i ∧ i<right+q*u then src right 2 i else barrier
  let s : Mem := fun _ => barrier
  let descend := advance b
  let regs (a : ℕ) := taskRegs s L q u n c l w k a h (inv^k%b)
  let f := descend.eval input (regs left)
  let p ← check B (advanceTime b q n c k) f
  let g := descend.eval p (regs right)
  let p ← check B (advanceTime b q n c k) g
  let e := (school b).eval p (frame s [L,q*n,c,left,right,product])
  let p ← check B (schoolTime b (q*n) c) e
  let y := (retreat b).eval p (regs product)
  let p ← check B (retreatTime b q u n c k) y
  for i in [:q] do
    for j in [:(2*u)] do
      let expect := word L (reference b u i j)
      let z := p (product+i*(2*u)+j)
      unless z == expect do
        throw <| IO.userError s!"mismatch b={b} n={n} row={i} col={j} got={z}, want={expect}"
  for i in [left-1,right-1,product-1,h-1,h+(k+1)*N] do
    unless p i == barrier do throw <| IO.userError s!"unexpected write {i}"
  let time := f.ticks+g.ticks+e.ticks+y.ticks
  let bd := 2*advanceTime b q n c k+schoolTime b (q*n) c+retreatTime b q u n c k
  let peak := max (max f.peak g.peak) (max e.peak y.peak)
  IO.println s!"b={b} L={L} q={q} u={u} radix={l}^{k} c={c} ticks={time}/{bd} peak={peak} ok"

def productChecks : IO Unit := do
  runLevel 3 4 2 1 2 1 2 1 1 2
  runLevel 3 4 2 2 4 2 2 1 2 2
  runLevel 3 4 1 5 8 4 2 2 3 2
  runLevel 4 3 2 2 3 2 3 1 1 3
  runLevel 2 5 1 7 9 6 3 3 2 1
  runLevel 9 3 1 5 8 4 2 2 3 5

end BSV2.Appendix.Product.Sample
