import BSV2.LunaSectionMachineArray

/-! The read-only array machine uses the array size in its jump guard.
The list is only a specification index and is absent from the fetch path. -/
namespace BSV2.RAM.Machine
variable {M R : ℕ} {P : List Instr} {code : Array Instr}

theorem array_size_eq (hc : code.toList = P) : code.size = P.length := by
  simpa using congrArg List.length hc

def nextROM (P : List Instr) (code : Array Instr) (hc : code.toList = P)
    (u : State P M R) : Option (State P M R) := do
  let a ← code[u.1.val]?
  let (j,v) ← a.act u.1.val u.2
  if hj : j ≤ code.size then
    return (⟨j,Nat.lt_succ_of_le (hj.trans_eq (array_size_eq hc))⟩,v)
  else none

theorem nextROM_eq (hc : code.toList = P) (u : State P M R) :
    nextROM P code hc u = next P u := by
  unfold nextROM next
  rw [array_fetch_eq hc]
  simp only [array_size_eq hc]

def runROM (P : List Instr) (code : Array Instr) (hc : code.toList = P) :
    ℕ → State P M R → Option (State P M R)
  | 0, x => some x
  | t+1, x => (nextROM P code hc x).bind (runROM P code hc t)

theorem runROM_eq (hc : code.toList = P) (t : ℕ) (x : State P M R) :
    runROM P code hc t x = run P t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [runROM,run,nextROM_eq hc]
    cases next P x with
    | none => rfl
    | some y => exact ih y

end BSV2.RAM.Machine
