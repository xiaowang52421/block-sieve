import BSV2.AppendixSampleScalar

/-!
The small physical tape uses the production serialization, header,
entry addressing and RAM interpreter. Data packing is checked against
a direct sum of shifted single bits, one term for each lane.
-/
namespace BSV2.Appendix.Gen.Sample
open RAM RAM.Planes RAM.Tape Kernel Tensor
open Emit

def q : Part 3 := ⟨3,Nat.mem_primeFactors.mpr ⟨by decide,dvd_refl _,by decide⟩⟩

def lanes := 7
def start := 7
def cap := 64
def lastWidth := 2
def source := start+2+Bank.extent 3 cap lastWidth+13
def location (k : ℕ) :=
  Bank.address (Bank.slot (start+2) cap lastWidth q) cap lastWidth k

def packed (x : ℕ → ℕ) : ℕ :=
  Planes.encode (b:=3) (L:=lanes) fun l => (x l.val : R)

def shifted (x : ℕ → ℕ) : ℕ :=
  ((List.range lanes).map (fun l => 2^(x l*lanes+l))).sum

def pageWords (k : ℕ) : IO (Array ℕ) := do
  let P := table k
  let u := 4*P.count+2^k
  unless u ≤ Emit.span cap k do
    throw <| IO.userError s!"page too small for k={k}, need {u}"
  let word := datum (digitEquiv 3).symm (cubeCode k) (cubeCode k) P (Emit.span cap k)
  return (Array.range u).map word

def pages : IO Mem := do
  let mut m : Mem := fun a => if a=start then cap else if a=start+1 then lastWidth else 109
  for k in [:lastWidth+1] do
    let words ← pageWords k
    let loc := location k
    let N := (table k).count
    m := fun a => if loc ≤ a ∧ a ≤ loc+Emit.span cap k then
      if a=loc+Emit.span cap k then N else
        if h : a-loc < words.size then words[a-loc] else 0
      else m a
  return m

def checkTrace {α : Type} (tag : String) (x : Trace α) (ticks : ℕ) : IO Unit := do
  unless x.valid && x.ticks ≤ ticks && x.peak < 2^32 do
    throw <| IO.userError s!"{tag} valid={x.valid} ticks={x.ticks}/{ticks} peak={x.peak}"

def checkRead (m s : Mem) (e : Expr) (tag : String) (ticks expect : ℕ) : IO Unit := do
  let y := e.eval m s
  checkTrace tag y ticks
  unless y.out == expect do
    throw <| IO.userError s!"{tag} read {y.out}, expected {expect}"

def checkTape (p : Mem) (k : ℕ) : IO Unit := do
  let inputs := (Array.range (2^k)).map (fun j => packed (fun l => data l j))
  let m : Mem := fun a => if source ≤ a then
    if h : a-source < inputs.size then inputs[a-source] else p a
    else p a
  let s := Bank.runRegs (fun _ => 201) start k lanes source
  let N := (table k).count
  let out := Bank.output source k N
  let size := Bank.need k N
  checkRead m s (Bank.loadCount q) "count" 106 N
  checkRead m s (Bank.loadOutput q) "output" 114 out
  checkRead m s (Bank.loadNeed q) "space" 121 size
  let y := (Bank.run q).eval m s
  checkTrace "run" y (Bank.runTime 3 k N)
  for i in [:2^k] do
    let want := shifted fun l => directValue k upperEntry (data l) i
    let got := y.out (out+i)
    unless got == want do
      throw <| IO.userError s!"k={k}, index {i}, word {got} != {want}"
  let stable := [0,start-1,start,start+1,location k,location k+Emit.span cap k,source-1,
      source+size,source+size+3] ++ (List.range (2^k)).map (source+·)
  for a in stable do
    unless y.out a == m a do throw <| IO.userError s!"memory corruption at {a}"
  IO.println s!"RAM k={k} lanes={lanes} ticks={y.ticks} peak={y.peak} gates={N} ok"

def tapeChecks : IO Unit := do
  let p ← pages
  for k in [:lastWidth+1] do checkTape p k

def tests : IO Unit := do
  scalarChecks
  tapeChecks

end BSV2.Appendix.Gen.Sample
