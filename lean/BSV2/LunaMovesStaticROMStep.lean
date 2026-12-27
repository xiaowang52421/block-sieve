import BSV2.LunaMovesStaticROMFetch

/-! The fixed image supplies every instruction fetch. No code is compiled or
converted into an array in the transition function. -/
namespace BSV2.RAM.Machine.UnitStep.StaticROM
open BitCost FiniteWords
variable {P : List Instr} {bits R : ℕ}

def advanceROM (im : Image P) (j : ℕ) (v : Data (2^bits) R) :
    Option (Configuration P bits R) :=
  if h : j ≤ im.main.size then
    some (enter (⟨j,Nat.lt_succ_of_le (h.trans_eq (by simpa using
      (congrArg List.length im.main_ok)))⟩,v))
  else none

theorem advanceROM_eq (im : Image P) (j : ℕ) (v : Data (2^bits) R) :
    advanceROM im j v = advance P j v := by
  simp [advanceROM, advance, im.main_eq]

def arithmeticROM (im : Image P) (hb : 8 ≤ 2^bits)
    (w : WordState P bits R) (d : ℕ) (o : Op)
    (x y : Fin (2^bits)) (s : Primitive.State bits) :
    Option (Configuration P bits R) := do
  let rom ← im.micros[opIndex o]?
  let z ← microStep im hb o (BitVec.ofFin x) (BitVec.ofFin y) s
  if z.pc.val = rom.size then
    let v ← w.2.set d z.out.toNat
    advanceROM im (w.1.val+1) v
  else return (w,.inside z)

private theorem micro_size (hb : 8 ≤ 2^bits) (o : Op) :
    (micro o).size = (code bits o).size := by
  simpa using congrArg List.length (micro_widen hb o)

theorem arithmeticROM_eq (im : Image P) (hb : 8 ≤ 2^bits)
    (w : WordState P bits R) (d : ℕ) (o : Op)
    (x y : Fin (2^bits)) (s : Primitive.State bits) :
    arithmeticROM im hb w d o x y s = arithmetic w d o x y s := by
  simp [arithmeticROM, im.micro_get, microStep_eq, micro_size hb o, arithmetic,
    advanceROM_eq]

def dispatchROM (im : Image P) (hb : 8 ≤ 2^bits)
    (w : WordState P bits R) : Instr → Phase bits → Option (Configuration P bits R)
  | .op d o i j, .ready => do
    let x ← w.2.read i
    let y ← w.2.read j
    if o.legal y.val then arithmeticROM im hb w d o x y (first bits) else none
  | .op d o i j, .inside s => do
    let x ← w.2.read i
    let y ← w.2.read j
    arithmeticROM im hb w d o x y s
  | .op .., .tested _ => none
  | .bz i _, .ready => do
    let x ← w.2.read i
    return (w,.tested (decide (x.val = 0)))
  | .bz _ j, .tested z => advanceROM im (if z then j else w.1.val+1) w.2
  | .lit d x, .ready => do
    let v ← w.2.set d x
    advanceROM im (w.1.val+1) v
  | .mov d i, .ready => do
    let x ← w.2.read i
    let v ← w.2.set d x.val
    advanceROM im (w.1.val+1) v
  | .load d i, .ready => do
    let x ← w.2.read i
    let v ← w.2.set d (w.2.mem x).val
    advanceROM im (w.1.val+1) v
  | .store i j, .ready => do
    let x ← w.2.read i
    let y ← w.2.read j
    advanceROM im (w.1.val+1) (w.2.put x y)
  | .jump j, .ready => advanceROM im j w.2
  | _, _ => none

theorem dispatchROM_eq (im : Image P) (hb : 8 ≤ 2^bits)
    (w : WordState P bits R) (i : Instr) (ph : Phase bits) :
    dispatchROM im hb w i ph = dispatch w i ph := by
  cases i <;> cases ph <;> simp [dispatchROM, dispatch, arithmeticROM_eq, advanceROM_eq]

def stepROM (im : Image P) (hb : 8 ≤ 2^bits)
    (s : Configuration P bits R) : Option (Configuration P bits R) := do
  let i ← im.main[s.1.1.val]?
  dispatchROM im hb s.1 i s.2

theorem stepROM_eq (im : Image P) (hb : 8 ≤ 2^bits)
    (s : Configuration P bits R) : stepROM im hb s = step s := by
  simp only [stepROM, im.main_eq, step]
  cases P.toArray[s.1.1.val]? with
  | none => rfl
  | some i => exact dispatchROM_eq im hb s.1 i s.2

def runROM (im : Image P) (hb : 8 ≤ 2^bits) :
    ℕ → Configuration P bits R → Option (Configuration P bits R)
  | 0, s => some s
  | t+1, s => (stepROM im hb s).bind (runROM im hb t)

theorem runROM_eq (im : Image P) (hb : 8 ≤ 2^bits) (t : ℕ)
    (s : Configuration P bits R) : runROM im hb t s = run t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [runROM, stepROM_eq, run]
    cases step s with
    | none => rfl
    | some s' => exact ih s'

def StopsROM (im : Image P) (hb : 8 ≤ 2^bits)
    (x y : Data (2^bits) R) (t : ℕ) :=
  runROM im hb t (enter (start P x)) = some (enter (stop P y))

theorem stopsROM_iff (im : Image P) (hb : 8 ≤ 2^bits)
    (x y : Data (2^bits) R) (t : ℕ) :
    StopsROM im hb x y t ↔ StopsAfter P x y t := by
  simp only [StopsROM, runROM_eq, StopsAfter]

end BSV2.RAM.Machine.UnitStep.StaticROM
