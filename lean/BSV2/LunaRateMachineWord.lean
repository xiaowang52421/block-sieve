import BSV2.MachineWord
import BSV2.LunaReachMachineWord

/-! The finite machine with the arithmetic instruction evaluated on bit vectors. -/
namespace BSV2.RAM.Machine
open Lower
variable {bits R : ℕ}

def wordAct (pc : ℕ) (w : Data (2^bits) R) : Instr → Option (ℕ × Data (2^bits) R)
  | .op d o a b => do
    let x ← w.read a
    let y ← w.read b
    if o.legal y.val then
      return (pc+1, ← w.set d (wordOp o ⟨x⟩ ⟨y⟩).toNat)
    else none
  | a => a.act pc w

def wordNext (P : List Instr) (w : State P (2^bits) R) : Option (State P (2^bits) R) := do
  let a ← P[w.1.val]?
  let (j,v) ← wordAct w.1.val w.2 a
  if hj : j ≤ P.length then return (⟨j,Nat.lt_succ_of_le hj⟩,v)
  else none

def wordRun (P : List Instr) : ℕ → State P (2^bits) R → Option (State P (2^bits) R)
  | 0, w => some w
  | t+1, w => (wordNext P w).bind (wordRun P t)

theorem wordOp_fin (o : Op) (x y : Fin (2^bits)) (hl : o.legal y.val = true)
    (hr : o.run x.val y.val < 2^bits) :
    (wordOp o ⟨x⟩ ⟨y⟩).toNat = o.run x.val y.val := by
  exact wordOp_toNat o ⟨x⟩ ⟨y⟩ hl hr

theorem wordAct_of_act {pc : ℕ} {w : Data (2^bits) R} {a : Instr} {z : ℕ × Data (2^bits) R}
    (h : a.act pc w = some z) : wordAct pc w a = some z := by
  cases a with
  | lit | mov | load | store | bz | jump => exact h
  | op d o a b =>
    cases ha : w.read a with
    | none => simp [Instr.act,ha] at h
    | some x =>
      cases hb : w.read b with
      | none => simp [Instr.act,ha,hb] at h
      | some y =>
        by_cases hl : o.legal y.val = true
        · have hr : o.run x.val y.val < 2^bits := by
            by_contra hn
            simp [Instr.act,ha,hb,hl,Data.set,hn] at h
          have he := wordOp_fin o x y hl hr
          simpa [wordAct,Instr.act,ha,hb,hl,he] using h
        · simp [Instr.act,ha,hb,hl] at h

theorem wordNext_of_next {P : List Instr} {w v : State P (2^bits) R}
    (h : next P w = some v) : wordNext P w = some v := by
  unfold next at h
  cases ha : P[w.1.val]? with
  | none => simp [ha] at h
  | some a =>
    cases ht : a.act w.1.val w.2 with
    | none => simp [ha,ht] at h
    | some z =>
      have hw := wordAct_of_act ht
      simp [ha,ht] at h
      simpa [wordNext,ha,hw] using h

theorem wordRun_of_run {P : List Instr} {t : ℕ} {w v : State P (2^bits) R}
    (h : run P t w = some v) : wordRun P t w = some v := by
  induction t generalizing w with
  | zero => simpa only [run,wordRun] using h
  | succ t ih =>
    cases hn : next P w with
    | none => simp [run,hn] at h
    | some u =>
      have hw := wordNext_of_next hn
      have ht : run P t u = some v := by simpa [run,hn] using h
      simpa [wordRun,hw] using ih ht

end BSV2.RAM.Machine



