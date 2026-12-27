import BSV2.LunaRateMachineWord
import BSV2.LunaSectionMachineROM

/-! The word-level machine with a preloaded, read-only instruction array. -/
namespace BSV2.RAM.Machine
variable {bits R : ℕ} {P : List Instr} {code : Array Instr}

def wordArrayNext (P : List Instr) (code : Array Instr) (hc : code.toList = P)
    (w : State P (2^bits) R) : Option (State P (2^bits) R) := do
  let a ← code[w.1.val]?
  let (j,v) ← wordAct w.1.val w.2 a
  if hj : j ≤ code.size then
    return (⟨j,Nat.lt_succ_of_le (hj.trans_eq (array_size_eq hc))⟩,v)
  else none

theorem wordArrayNext_eq (hc : code.toList = P) (w : State P (2^bits) R) :
    wordArrayNext P code hc w = wordNext P w := by
  unfold wordArrayNext wordNext
  rw [array_fetch_eq hc]
  simp only [array_size_eq hc]

def wordArrayRun (P : List Instr) (code : Array Instr) (hc : code.toList = P) :
    ℕ → State P (2^bits) R → Option (State P (2^bits) R)
  | 0, w => some w
  | t+1, w => (wordArrayNext P code hc w).bind (wordArrayRun P code hc t)

theorem wordArrayRun_eq (hc : code.toList = P) (t : ℕ) (w : State P (2^bits) R) :
    wordArrayRun P code hc t w = wordRun P t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [wordArrayRun,wordRun,wordArrayNext_eq hc]
    cases wordNext P w with
    | none => rfl
    | some v => exact ih v

theorem wordArrayRun_of_run (hc : code.toList = P) {t : ℕ}
    {w v : State P (2^bits) R} (h : run P t w = some v) :
    wordArrayRun P code hc t w = some v :=
  (wordArrayRun_eq hc t w).trans (wordRun_of_run h)

end BSV2.RAM.Machine
