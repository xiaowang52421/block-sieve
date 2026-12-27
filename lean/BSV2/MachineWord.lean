import BSV2.MachineStep
import BSV2.LunaMovesFinite

/-! A separate partial transition function over finite words. Out-of-range register numbers, overflows, division by zero and invalid jumps are rejected. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {R : ℕ}

structure Data (M R : ℕ) where
  mem : WMem M
  regs : Fin R → Fin M

def Models (s : Cfg) (w : Data M R) : Prop :=
  (∀ a : Fin M, s.mem a.val = (w.mem a).val) ∧
  (∀ i : Fin R, s.regs i.val = (w.regs i).val)

def Data.read (w : Data M R) (a : ℕ) : Option (Fin M) :=
  if h : a<R then some (w.regs ⟨a,h⟩) else none

def Data.set (w : Data M R) (d x : ℕ) : Option (Data M R) :=
  if h : d<R ∧ x<M then
    some { w with regs := Function.update w.regs ⟨d,h.1⟩ ⟨x,h.2⟩ }
  else none

def Data.put (w : Data M R) (a x : Fin M) : Data M R :=
  { w with mem := Function.update w.mem a x }

def Instr.act (pc : ℕ) (w : Data M R) : Instr → Option (ℕ × Data M R)
  | .lit d x => do return (pc+1,← w.set d x)
  | .mov d a => do return (pc+1,← w.set d (← w.read a).val)
  | .load d a => do return (pc+1,← w.set d (w.mem (← w.read a)).val)
  | .store a v => do return (pc+1,w.put (← w.read a) (← w.read v))
  | .op d o a b => do
    let x ← w.read a
    let y ← w.read b
    if o.legal y.val then return (pc+1,← w.set d (o.run x.val y.val))
    else none
  | .bz t a => do return (if (← w.read t).val = 0 then a else pc+1,w)
  | .jump a => some (a,w)

abbrev State (P : List Instr) (M R : ℕ) := Fin (P.length+1) × Data M R

def next (P : List Instr) (u : State P M R) : Option (State P M R) := do
  let a ← P[u.1.val]?
  let (j,v) ← a.act u.1.val u.2
  if hj : j ≤ P.length then return (⟨j,Nat.lt_succ_of_le hj⟩,v)
  else none

def run (P : List Instr) : ℕ → State P M R → Option (State P M R)
  | 0, x => some x
  | t+1, x => (next P x).bind (run P t)

def start (P : List Instr) (w : Data M R) : State P M R := (0,w)
def stop (P : List Instr) (w : Data M R) : State P M R := (Fin.last P.length,w)

def Halts (P : List Instr) (T : ℕ) (w v : Data M R) :=
  ∃ t ≤ T, run P t (start P w) = some (stop P v)

end BSV2.RAM.Machine
