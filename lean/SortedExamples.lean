import BSV2.LunaMovesStaticROMStep
import BSV2.LunaReachAscending
import BSV2.LunaScaleMachineRoom

/-! Executable regression of the actual compiled program on sorted quotient tables.
The reference enumerates quotient values and all pairs of their differences. -/
open BSV2 BSV2.RAM BSV2.RAM.Machine BSV2.RAM.Machine.UnitStep
open BSV2.RAM.Machine.UnitStep.StaticROM BSV2.RAM.Ascending

def quotientList (n : ℕ) : List ℕ :=
  (((List.range n).map (fun i => n / (i+1))).eraseDups).reverse

def diffs (b : ℕ) (v : List ℕ) : List ℕ :=
  (List.range v.length).map fun i =>
    (v[i]! + b - (if i = 0 then 0 else v[i-1]!)) % b

def pairReference (b : ℕ) (qs f g : List ℕ) (q : ℕ) : ℕ :=
  let df := diffs b f
  let dg := diffs b g
  ((List.range qs.length).foldl (fun acc i =>
    (List.range qs.length).foldl (fun sum j =>
      if qs[i]! * qs[j]! ≤ q then sum + df[i]! * dg[j]! else sum) acc) 0) % b

def sampleTable (b seed : ℕ) (qs : List ℕ) : List ℕ :=
  qs.map fun q =>
    match seed with
    | 0 => 0
    | 1 => if q = 1 then 1 else 0
    | 2 => (q*q+3*q+5) % b
    | _ => (seed*(q+7)^2+(q+seed)^3+11) % b

def initWord (n b junk : ℕ) (f g : List ℕ) (a : ℕ) : ℕ :=
  if a ≥ base n && a < base n + slots n then
    f[a - base n]!
  else if a ≥ base n + slots n && a < base n + 2 * slots n then
    g[a - (base n + slots n)]!
  else
    1 + (junk + 7*a + a*a) % (b+31)

def testCode : List Instr :=
  Machine.compile (.seq Ascending.unpack (.seq (fallback 6) Ascending.pack))

def testR : ℕ := Machine.slots testCode + 2
def testBits : ℕ := 64

def initialData (n junk : ℕ) (f g : List ℕ) : Data (2^testBits) testR where
  mem a := Fin.ofNat _ (initWord n 6 junk f g a.val)
  regs i := Fin.ofNat _ (if i.val = 0 then n else 1 + (junk+i.val) % 29)

structure RunResult where
  data : Data (2^testBits) testR
  steps : ℕ
  instructions : ℕ

def drive (im : Image testCode) :
    ℕ → Configuration testCode testBits testR → ℕ → ℕ → Except String RunResult
  | 0, _, _, _ => .error "unit-step fuel exhausted"
  | fuel+1, s, steps, instrs =>
    if s.1.1.val = im.main.size then
      match s.2 with
      | .ready =>
        if (stepROM im (by decide) s).isSome then .error "step after halt"
        else .ok ⟨s.1.2, steps, instrs⟩
      | _ => .error "halt inside a macro"
    else
      match stepROM im (by decide) s with
      | none => .error s!"stuck at pc={s.1.1.val}, steps={steps}"
      | some s' =>
        let inc := match s.2 with
          | .ready => 1
          | _ => 0
        drive im fuel s' (steps+1) (instrs+inc)

def checkTables (im : Image testCode) (n junk : ℕ) (f g : List ℕ) :
    Except String (ℕ × ℕ × ℕ) := do
  let qs := quotientList n
  if qs.length != slots n then
    throw s!"quotient count mismatch n={n}: {qs.length} vs {slots n}"
  for i in List.range qs.length do
    if entry n (sortedSlot n (i+1)) != qs[i]! then
      throw s!"quotient order mismatch n={n}, index={i}"
  if f.length != qs.length || g.length != qs.length ||
      f.any (· ≥ 6) || g.any (· ≥ 6) then
    throw s!"invalid table values n={n}"
  if (n+2)^10 > 2^testBits-1 then
    throw s!"word too small for the proved budget n={n}"
  let initial := initialData n junk f g
  for i in List.range qs.length do
    if (initial.mem (Fin.ofNat _ (addr n 0 (i+1)))).val != f[i]! ||
       (initial.mem (Fin.ofNat _ (addr n 1 (i+1)))).val != g[i]! then
      throw s!"initial tables mismatch n={n}, index={i}"
  let result ← drive im 50000000 (enter (Machine.start testCode initial)) 0 0
  let bound := 160 * (20000 * (n.sqrt+1) + directTime n)
  if result.steps > bound then
    throw s!"time bound exceeded n={n}: {result.steps} > {bound}"
  for i in List.range qs.length do
    let q := qs[i]!
    let want := pairReference 6 qs f g q
    let read (a : ℕ) := (result.data.mem (Fin.ofNat _ a)).val
    if read (addr n 0 (i+1)) != f[i]! || read (addr n 1 (i+1)) != g[i]! then
      throw s!"external input changed n={n}, index={i}"
    let old := sortedSlot n (i+1)
    if read (cell 0 old) != f[i]! || read (cell 1 old) != g[i]! then
      throw s!"unpacked input mismatch n={n}, index={i}"
    if read (cell 2 old) != want then
      throw s!"internal output mismatch n={n}, q={q}: got {read (cell 2 old)}, expected {want}"
    if read (addr n 2 (i+1)) != want then
      throw s!"packed output mismatch n={n}, q={q}: got {read (addr n 2 (i+1))}, expected {want}"
  return (result.steps, result.instructions, qs.length)

def main : IO Unit := do
  if Machine.room testCode > testBits then
    throw (IO.userError "program does not fit the chosen word width")
  let im := image testCode
  let mut cases := 0
  let mut outputs := 0
  let mut steps := 0
  let mut instrs := 0
  for n in [0, 1, 2, 3, 4, 5, 8, 9, 16, 25] do
    let qs := quotientList n
    for (left,right,junk) in [(0,1,11), (1,1,23), (2,3,17)] do
      let f := sampleTable 6 left qs
      let g := sampleTable 6 right qs
      match checkTables im n junk f g with
      | .error e => throw (IO.userError e)
      | .ok (a, b, c) =>
        cases := cases+1
        steps := steps+a
        instrs := instrs+b
        outputs := outputs+c
  for x in List.range 6 do
    for y in List.range 6 do
      match checkTables im 1 (x+y+7) [x] [y] with
      | .error e => throw (IO.userError e)
      | .ok (a, b, c) =>
        cases := cases+1
        steps := steps+a
        instrs := instrs+b
        outputs := outputs+c
  IO.println s!"PASS {cases} runs, {outputs} outputs, {steps} unit steps, {instrs} instructions"
