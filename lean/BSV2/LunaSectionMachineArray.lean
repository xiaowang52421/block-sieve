import BSV2.LunaSectionMachineSlots
import BSV2.LunaSectionMachineUnique

/-! Store the fixed instruction list once in a read-only array. Execution
fetches from that array, with the same checked transition as the list model. -/
namespace BSV2.RAM.Machine
variable {M R : ℕ} {P : List Instr}

theorem array_fetch_eq {code : Array Instr} (hc : code.toList = P) (i : ℕ) :
    code[i]? = P[i]? := by
  rw [← hc]
  simp

theorem toArray_fetch_eq (P : List Instr) (i : ℕ) : P.toArray[i]? = P[i]? := by
  simp

def nextArray (P : List Instr) (code : Array Instr) (u : State P M R) :
    Option (State P M R) := do
  let a ← code[u.1.val]?
  let (j,v) ← a.act u.1.val u.2
  if hj : j ≤ P.length then return (⟨j,Nat.lt_succ_of_le hj⟩,v)
  else none

theorem nextArray_eq {code : Array Instr} (hc : code.toList = P) (u : State P M R) :
    nextArray P code u = next P u := by
  unfold nextArray next
  rw [array_fetch_eq hc]

def runArray (P : List Instr) (code : Array Instr) : ℕ → State P M R → Option (State P M R)
  | 0, x => some x
  | t+1, x => (nextArray P code x).bind (runArray P code t)

theorem runArray_eq {code : Array Instr} (hc : code.toList = P) (t : ℕ) (x : State P M R) :
    runArray P code t x = run P t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [runArray,run,nextArray_eq hc]
    cases next P x with
    | none => rfl
    | some y => exact ih y

end BSV2.RAM.Machine
