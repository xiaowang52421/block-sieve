import BSV2.LunaReachBitCost

/-! A finite-word machine for the primitive instructions in the bit-cost macros.
The two input words are read-only. A comparison writes one bit, and control
flow reads that bit. Instruction addresses and the result are finite words. -/
namespace BSV2.RAM.Machine.BitCost.Primitive

inductive Test where
  | ltXY | ltYX | eq
  deriving DecidableEq, Repr

inductive Instr (w : ℕ) where
  | prim (op : Prim)
  | copyX | copyY | zero | one
  | cmp (test : Test)
  | brFalse (target : Fin (2^w))
  | jump (target : Fin (2^w))
  deriving Repr

structure State (w : ℕ) where
  pc : Fin (2^w)
  out : BitVec w
  flag : Bool
  deriving DecidableEq, Repr

def addr (w n : ℕ) : Fin (2^w) :=
  ⟨n % (2^w), Nat.mod_lt _ (by positivity)⟩

@[simp] theorem addr_val {w n : ℕ} (h : n < 2^w) :
    (addr w n).val = n := Nat.mod_eq_of_lt h

def next {w : ℕ} (s : State w) : Fin (2^w) := addr w (s.pc.val+1)

def testValue : Test → BitVec w → BitVec w → Bool
  | .ltXY, x, y => decide (x < y)
  | .ltYX, x, y => decide (y < x)
  | .eq, x, y => decide (x = y)

/-- A single word operation, with no macro evaluation. -/
def primValue : Prim → BitVec w → BitVec w → BitVec w
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .mod, x, y => x%y
  | .band, x, y => x &&& y
  | .bor, x, y => x ||| y
  | .bxor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat

theorem primValue_eq (op : Prim) (x y : BitVec w) :
    primValue op x y = op.eval x y := by
  cases op <;> rfl

/-- Execute one instruction. The program counter wraps as a word. -/
def act {w : ℕ} (x y : BitVec w) (s : State w) : Instr w → State w
  | .prim op => { s with pc := next s, out := primValue op x y }
  | .copyX => { s with pc := next s, out := x }
  | .copyY => { s with pc := next s, out := y }
  | .zero => { s with pc := next s, out := 0 }
  | .one => { s with pc := next s, out := 1 }
  | .cmp test => { s with pc := next s, flag := testValue test x y }
  | .brFalse target => { s with pc := if s.flag then next s else target }
  | .jump target => { s with pc := target }

def step {w : ℕ} (rom : List (Instr w)) (x y : BitVec w) (s : State w) :
    Option (State w) := do
  let i ← rom[s.pc.val]?
  return act x y s i

def run {w : ℕ} (rom : List (Instr w)) (x y : BitVec w) :
    ℕ → State w → Option (State w)
  | 0, s => some s
  | n+1, s => (step rom x y s).bind (run rom x y n)

theorem run_add {w : ℕ} (rom : List (Instr w)) (x y : BitVec w)
    (a b : ℕ) (s : State w) :
    run rom x y (a+b) s = (run rom x y a s).bind (run rom x y b) := by
  induction a generalizing s with
  | zero => simp only [Nat.zero_add, run, Option.bind_some]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run, Option.bind_assoc]
    cases h : step rom x y s with
    | none => rfl
    | some u => exact ih u

theorem step_at {w : ℕ} {rom : List (Instr w)} {x y : BitVec w}
    {s : State w} {i : Instr w} (h : rom[s.pc.val]? = some i) :
    step rom x y s = some (act x y s i) := by
  simp [step, h]

theorem next_val {w : ℕ} {s : State w} (h : s.pc.val+1 < 2^w) :
    (next s).val = s.pc.val+1 := addr_val h

end BSV2.RAM.Machine.BitCost.Primitive

