import BSV2.RAMShort

/-! Compare the finite program against direct integer multiplication
with a separate modular reduction after each complete coefficient. -/
open BSV2.RAM BSV2.RAM.Short

def inputWord (b seed i : Nat) : Nat :=
  (i*i*(13+seed) + (i+7)*(11+seed) + seed^3 + b-1) % b

def directWord (b K t : Nat) : Nat :=
  (List.range K |>.foldl (fun z i =>
    if i ≤ t ∧ t-i < K then z+inputWord b 13 i*inputWord b 29 (t-i) else z) 0) % b

def testShort (D h k : Nat) : IO Nat := do
  let X := 2^h
  let K := 2^k
  let b := 2^X+1
  let J : Job := ⟨X,h,k,K,4,7+K,11+2*K,17+4*K⟩
  let P := J.w+space D h K
  let B := max P (b*b+2*b)
  let mem : Mem := fun i =>
    if J.a ≤ i ∧ i < J.a+K then inputWord b 13 (i-J.a)
    else if J.b ≤ i ∧ i < J.b+K then inputWord b 29 (i-J.b)
    else 34
  let tr := (program D).eval mem (J.regs (fun _ => 199))
  unless tr.valid && tr.peak ≤ B && tr.ticks ≤ duration D h K do
    throw <| IO.userError s!"trace D={D}, h={h}, k={k}, peak={tr.peak}, B={B}, ticks={tr.ticks}"
  for i in [0:2*K] do
    let z := directWord b K i
    unless tr.out (J.u+i) == z do
      throw <| IO.userError s!"D={D}, h={h}, k={k}, i={i}, got {tr.out (J.u+i)}, expected {z}"
  for i in [0:J.u] do
    unless tr.out i == mem i do
      throw <| IO.userError s!"input damaged at {i}"
  unless tr.out P == mem P do throw <| IO.userError "suffix damaged"
  return 2*K

def main : IO Unit := do
  let mut count := 0
  let mut n := 0
  for D in [0,1,2,3,32] do
    for h in [0:6] do
      for k in [0:min (D*h) 5+1] do
        count := count + (← testShort D h k)
        n := n+1
  IO.println s!"PASS {count} exact word products over {n} lengths, depths and moduli"
