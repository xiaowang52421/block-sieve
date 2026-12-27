import BSV2.AppendixSampleTable

/-!
Independent numerical reference calculations. The address-based
evaluator checks every source and output against already computed
wires. All small arithmetic is carried out directly modulo three.
-/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor

def values {X : Type} {p : ℕ} (c : X ≃ Fin p) (P : DAG R X X)
    (x : ℕ → ℕ) : IO (Array ℕ) := do
  let mut state := ((Array.range p).map x).push 0
  for i in List.finRange P.count do
    let g := P.gate i
    let u := offset c g.left
    let v := offset c g.right
    if hu : u < state.size then
      if hv : v < state.size then
        state := state.push ((g.a.val * state[u]+g.b.val * state[v])%3)
      else throw <| IO.userError s!"gate {i.val}, bad right source {v}"
    else throw <| IO.userError s!"gate {i.val}, bad left source {u}"
  let mut outputs := #[]
  for i in List.finRange p do
    let u := offset c (P.output (c.symm i))
    if h : u < state.size then
      outputs := outputs.push state[u]
    else throw <| IO.userError s!"output {i.val}, bad source {u}"
  return outputs

def dftEntry (k i j : ℕ) :=
  ((List.range k).foldl (fun r u => if (i &&& j).testBit u then 3-r else r) 1)

def upperEntry (i j : ℕ) := if i &&& j = i then 1 else 0

def directValue (k : ℕ) (a : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  ((List.range (2^k)).foldl (fun r j => r + a i j * x j) 0)%3

def data (lane i : ℕ) := ((i+1)*(lane+2) + i/(lane+1) + (i ^^^ lane))%3

def checkValues {X : Type} (k : ℕ) (tag : String) (c : X ≃ Fin (2^k))
    (P : DAG R X X) (a : ℕ → ℕ → ℕ) : IO Unit := do
  let sample (seed : String) (x : ℕ → ℕ) : IO Unit := do
    let got ← values c P x
    let want := (Array.range (2^k)).map (directValue k a x)
    unless got == want do
      throw <| IO.userError s!"{tag}, k={k}, {seed}: {got} != {want}"
  if k ≤ 3 then
    for j in [:2^k] do sample s!"basis {j}" (fun i => if i=j then 1 else 0)
  for lane in [:3] do sample s!"lane {lane}" (data lane)
  IO.println s!"{tag} k={k} gates={P.count} ok"

def scalarChecks : IO Unit := do
  for k in [:8] do checkValues k "DFT" (planeOrder 2 k) (fourier k) (dftEntry k)
  for k in [:5] do checkValues k "shear" (cubeCode k) (table k) upperEntry

end BSV2.Appendix.Gen.Sample
