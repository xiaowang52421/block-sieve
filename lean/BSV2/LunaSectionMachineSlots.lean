import BSV2.MachineWord

/-! Successful instructions access only the finite register file. A single
program-wide allocation of `slots P` registers suffices for every fetch. -/
namespace BSV2.RAM.Machine
variable {M R pc j : ℕ} {w v : Data M R} {a : Instr}

theorem Instr.act_slots (h : a.act pc w = some (j,v)) : a.slots ≤ R := by
  cases a with
  | lit d x =>
    have hd : d < R := by
      by_contra! hd
      simp [Instr.act,Data.set,Nat.not_lt.mpr hd] at h
    change d+1 ≤ R
    omega
  | mov d a | load d a =>
    have ha : a < R := by
      by_contra! ha
      simp [Instr.act,Data.read,Nat.not_lt.mpr ha] at h
    have hd : d < R := by
      by_contra! hd
      simp [Instr.act,Data.read,Data.set,ha,Nat.not_lt.mpr hd] at h
    change max d a+1 ≤ R
    omega
  | store a b =>
    have ha : a < R := by
      by_contra! ha
      simp [Instr.act,Data.read,Nat.not_lt.mpr ha] at h
    have hb : b < R := by
      by_contra! hb
      simp [Instr.act,Data.read,ha,Nat.not_lt.mpr hb] at h
    change max a b+1 ≤ R
    omega
  | op d o a b =>
    have ha : a < R := by
      by_contra! ha
      simp [Instr.act,Data.read,Nat.not_lt.mpr ha] at h
    have hb : b < R := by
      by_contra! hb
      simp [Instr.act,Data.read,ha,Nat.not_lt.mpr hb] at h
    have hd : d < R := by
      by_contra! hd
      simp [Instr.act,Data.read,Data.set,ha,hb,Nat.not_lt.mpr hd] at h
    change max d (max a b)+1 ≤ R
    omega
  | bz t target =>
    have ht : t < R := by
      by_contra! ht
      simp [Instr.act,Data.read,Nat.not_lt.mpr ht] at h
    change t+1 ≤ R
    omega
  | jump target => exact Nat.zero_le _

theorem next_slots {P : List Instr} {x y : State P M R} (h : next P x = some y) :
    x.1.val < P.length ∧ ∃ a, P[x.1.val]? = some a ∧ a.slots ≤ R := by
  unfold next at h
  cases ha : P[x.1.val]? with
  | none => simp [ha] at h
  | some a =>
    cases hb : a.act x.1.val x.2 with
    | none => simp [ha,hb] at h
    | some z =>
      refine ⟨(List.getElem?_eq_some_iff.mp ha).choose, a, rfl, ?_⟩
      exact Instr.act_slots hb

theorem load_act (w : Data M R) {d a : ℕ} (hd : d < R) (ha : a < R) (pc : ℕ) :
    (Instr.load d a).act pc w =
      some (pc+1, {w with regs := Function.update w.regs ⟨d,hd⟩ (w.mem (w.regs ⟨a,ha⟩))}) := by
  simp [Instr.act,Data.read,Data.set,ha,hd]

theorem store_act (w : Data M R) {a b : ℕ} (ha : a < R) (hb : b < R) (pc : ℕ) :
    (Instr.store a b).act pc w =
      some (pc+1,w.put (w.regs ⟨a,ha⟩) (w.regs ⟨b,hb⟩)) := by
  simp [Instr.act,Data.read,ha,hb]

end BSV2.RAM.Machine

