import BSV2.UnitStepMain

/-! Executable regression tests of the actual finite-word unit-step machine.
The reference calculation below directly sums all positive factor pairs. -/
open BSV2 BSV2.RAM BSV2.RAM.Machine BSV2.RAM.FiniteWords
open BSV2.RAM.Machine.UnitStep

def sampleValue (seed i : ℕ) : ℕ :=
  (seed * (i+5)^2 + (i+13)^3 + (seed+i)*9) % 103

def referenceValue (b a d q : ℕ) : ℕ :=
  ((List.range q).foldl (fun total i =>
    (List.range q).foldl (fun subtotal j =>
      if (i+1)*(j+1) ≤ q then subtotal + sampleValue a (i+1)*sampleValue d (j+1)
      else subtotal) total) 0) % b

def prefixValue (b seed q : ℕ) : ℕ :=
  ((List.range q).foldl (fun total i => total + sampleValue seed (i+1)) 0) % b

def initialWord (n b a d junk addr : ℕ) : ℕ :=
  let q := entry n (addr / 3)
  if addr / 3 = 0 || slots n < addr / 3 then 1 + (junk + addr) % 29
  else match addr % 3 with
    | 0 => prefixValue b a q
    | 1 => prefixValue b d q
    | _ => 1 + (junk + addr) % 29

def testProgram : List Instr := Machine.compile (fallback 6)
def testRegisters : ℕ := slots testProgram + 1

def initialData (n junk : ℕ) : Data (wordSize n 64) testRegisters where
  mem a := Fin.ofNat _ (initialWord n 6 (3*n+35) (4*n+97) junk a.val)
  regs i := Fin.ofNat _ (if i.val = 0 then n else 1 + (junk+i.val) % 29)

structure Result (M R : ℕ) where
  data : Data M R
  steps : ℕ
  bill : ℕ
  instructions : ℕ

/-- Execute the actual unit step and independently sum the measured instruction
costs each time the machine enters a high-level instruction. -/
def drive (P : List Instr) {bits R : ℕ} (length : ℕ) :
    ℕ → Configuration P bits R → ℕ → ℕ → ℕ → Except String (Result (2^bits) R)
  | 0, _, _, _, _ => .error "unit-step fuel exhausted"
  | fuel+1, s, ticks, bill, instructions =>
    if s.1.1.val = length then
      match s.2 with
      | .ready =>
        match UnitStep.step s with
        | none => .ok ⟨s.1.2, ticks, bill, instructions⟩
        | some _ => .error "extra step after halt"
      | _ => .error "halt inside a macro"
    else
      let charge := match s.2 with
        | .ready => (meteredNext P s.1).map (fun (_, c) => (c, 1))
        | _ => some (0, 0)
      match charge with
      | none => .error "metered instruction failed"
      | some (c, a) =>
        match UnitStep.step s with
        | none => .error "unit step failed before halt"
        | some next => drive P length fuel next (ticks+1) (bill+c) (instructions+a)

def checkCase (n junk : ℕ) : Except String (ℕ × ℕ × ℕ) := do
  let P := testProgram
  let M := wordSize n 64
  if testRegisters ≥ M || P.length ≥ M then
    throw s!"program does not fit for n={n}"
  let data := initialData n junk
  let start := enter (Machine.start P data)
  let result ← drive P P.length 2000000 start 0 0 0
  if result.steps ≠ result.bill then
    throw s!"cost mismatch n={n}, junk={junk}, unit={result.steps}, measured={result.bill}"
  let some (metered, charge) := meteredRun P result.instructions (Machine.start P data)
    | throw s!"independent metered run failed n={n}, junk={junk}"
  if metered.1.val ≠ P.length || (meteredNext P metered).isSome then
    throw s!"metered run did not stop exactly n={n}, junk={junk}"
  if charge ≠ result.steps then
    throw s!"independent meter mismatch n={n}, junk={junk}, unit={result.steps}, metered={charge}"
  for i in List.range (slots n) do
    let q := entry n (i+1)
    let address := cell 2 (i+1)
    if h : address < M then
      let got := (result.data.mem ⟨address,h⟩).val
      let want := referenceValue 6 (3*n+35) (4*n+97) q
      let meteredGot := (metered.2.mem ⟨address,h⟩).val
      if meteredGot ≠ got then
        throw s!"metered output mismatch n={n}, junk={junk}, q={q}, unit={got}, metered={meteredGot}"
      if got ≠ want then
        throw s!"wrong n={n}, junk={junk}, q={q}, got={got}, expected={want}"
    else
      throw s!"output address outside word n={n}, address={address}"
  return (result.steps, result.instructions, slots n)

def main : IO Unit := do
  if room testProgram > 64 then
    throw (IO.userError "compiled program exceeds the selected word width")
  let mut cases := 0
  let mut outputs := 0
  let mut steps := 0
  let mut instructions := 0
  for n in [0, 1, 2, 3, 4, 5, 8, 9] do
    for junk in [11, 23] do
      match checkCase n junk with
      | .error e => throw (IO.userError e)
      | .ok (a, b, c) =>
        cases := cases+1
        steps := steps+a
        instructions := instructions+b
        outputs := outputs+c
  IO.println s!"PASS {cases} runs, {outputs} coefficients, {steps} unit steps, {instructions} metered instructions"
