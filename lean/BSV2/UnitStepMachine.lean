import BSV2.MeterLiteral
import BSV2.LunaMovesPrimitiveArray

/-! A deterministic unit-step machine. Control returns to the main array at the end of each short arithmetic block. The zero-test and its branch are separate instructions. Timing is defined by iteration alone. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

inductive Phase (bits : ℕ) where
  | ready
  | tested (zero : Bool)
  | inside (s : Primitive.State bits)

abbrev Configuration (P : List Instr) (bits R : ℕ) := WordState P bits R × Phase bits

def enter (w : WordState P bits R) : Configuration P bits R := (w,.ready)

def advance (P : List Instr) (j : ℕ) (v : Data (2^bits) R) :
    Option (Configuration P bits R) :=
  if h : j ≤ P.length then some (enter (⟨j,Nat.lt_succ_of_le h⟩,v)) else none

def code (bits : ℕ) (o : Op) :=
  (Primitive.compile bits 0 (macroCode o)).toArray

def first (bits : ℕ) : Primitive.State bits := ⟨0,0,false⟩

def arithmetic (w : WordState P bits R) (d : ℕ) (o : Op)
    (x y : Fin (2^bits)) (s : Primitive.State bits) :
    Option (Configuration P bits R) := do
  let z ← Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) s
  if z.pc.val = (code bits o).size then
    let v ← w.2.set d z.out.toNat
    advance P (w.1.val+1) v
  else return (w,.inside z)

def dispatch (w : WordState P bits R) : Instr → Phase bits →
    Option (Configuration P bits R)
  | .op d o i j, .ready => do
    let x ← w.2.read i
    let y ← w.2.read j
    if o.legal y.val then arithmetic w d o x y (first bits) else none
  | .op d o i j, .inside s => do
    let x ← w.2.read i
    let y ← w.2.read j
    arithmetic w d o x y s
  | .bz i _, .ready => do
    let x ← w.2.read i
    return (w,.tested (decide (x.val = 0)))
  | .bz _ j, .tested z => advance P (if z then j else w.1.val+1) w.2
  | .lit d x, .ready => do
    let v ← w.2.set d x
    advance P (w.1.val+1) v
  | .mov d i, .ready => do
    let x ← w.2.read i
    let v ← w.2.set d x.val
    advance P (w.1.val+1) v
  | .load d i, .ready => do
    let x ← w.2.read i
    let v ← w.2.set d (w.2.mem x).val
    advance P (w.1.val+1) v
  | .store i j, .ready => do
    let x ← w.2.read i
    let y ← w.2.read j
    advance P (w.1.val+1) (w.2.put x y)
  | .jump j, .ready => advance P j w.2
  | _, _ => none

def step (s : Configuration P bits R) : Option (Configuration P bits R) := do
  let i ← P.toArray[s.1.1.val]?
  dispatch s.1 i s.2

def run : ℕ → Configuration P bits R → Option (Configuration P bits R)
  | 0, s => some s
  | t+1, s => (step s).bind (run t)

def StopsAfter (P : List Instr) (x y : Data (2^bits) R) (t : ℕ) :=
  run t (enter (start P x)) = some (enter (stop P y))

end BSV2.RAM.Machine.UnitStep
