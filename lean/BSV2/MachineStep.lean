import BSV2.LunaEdgesLowerBasic

/-! Straight-line word operations and absolute jumps. A successful path checks the operands, result and legality of every instruction, without using the source evaluator. The step count is exact. -/
namespace BSV2.RAM.Machine
open Lower

inductive Instr where
  | lit (d x : ℕ)
  | mov (d a : ℕ)
  | load (d a : ℕ)
  | store (a v : ℕ)
  | op (d : ℕ) (o : Op) (a b : ℕ)
  | bz (t target : ℕ)
  | jump (target : ℕ)

def Instr.step (pc : ℕ) (s : Cfg) : Instr → ℕ × Trace Cfg
  | .lit d x => (pc+1,Trace.pay (s.set d x) 1 x)
  | .mov d a => (pc+1,Trace.pay (s.set d (s.regs a)) 1 (s.regs a))
  | .load d a => (pc+1,Trace.pay (s.set d (s.mem (s.regs a))) 1
      (max (s.regs a) (s.mem (s.regs a))))
  | .store a v => (pc+1,Trace.pay (s.put (s.regs a) (s.regs v)) 1
      (max (s.regs a) (s.regs v)))
  | .op d o a b => (pc+1,⟨s.set d (o.run (s.regs a) (s.regs b)),o.time,
      max (s.regs a) (max (s.regs b) (o.run (s.regs a) (s.regs b))),o.legal (s.regs b)⟩)
  | .bz t a => (if s.regs t = 0 then a else pc+1,Trace.pay s 1 (s.regs t))
  | .jump a => (a,Trace.pay s 1 0)

def Instr.slots : Instr → ℕ
  | .lit d _ => d+1
  | .mov d a | .load d a | .store d a => max d a+1
  | .op d _ a b => max d (max a b)+1
  | .bz t _ => t+1
  | .jump _ => 0

def slots (P : List Instr) := (P.map Instr.slots).foldr max 0

inductive Path (P : List Instr) (M : ℕ) : ℕ → ℕ → Cfg → ℕ → Cfg → Prop where
  | nil (i : ℕ) (s : Cfg) : Path P M 0 i s i s
  | cons {i j k t : ℕ} {s u : Cfg} {a : Instr} {r : Trace Cfg}
      (h : P[i]? = some a) (he : a.step i s = (j,r)) (hp : r.peak < M) (hv : r.valid = true)
      (tail : Path P M t j r.out k u) : Path P M (t+1) i s k u

variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

theorem Path.one {a : Instr} {r : Trace Cfg} (h : P[i]? = some a)
    (he : a.step i s = (j,r)) (hp : r.peak < M) (hv : r.valid = true) :
    Path P M 1 i s j r.out :=
  .cons h he hp hv (.nil _ _)

theorem Path.trans {d : ℕ} (h : Path P M t i s j u) (g : Path P M d j u k v) :
    Path P M (t+d) i s k v := by
  induction h with
  | nil => simpa only [zero_add] using g
  | cons ht he hp hv _ ih =>
    rw [Nat.succ_add]
    exact .cons ht he hp hv (ih g)

theorem Path.pc_le (h : Path P M t i s j u) (hj : j ≤ P.length) : i ≤ P.length := by
  cases h with
  | nil => exact hj
  | cons ht _ _ _ _ => exact (List.getElem?_eq_some_iff.mp ht).choose.le

theorem slots_le {a : Instr} (h : P[i]? = some a) : a.slots ≤ slots P := by
  have ha := List.mem_of_getElem? h
  clear h
  induction P with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.mem_cons] at ha
    change a.slots ≤ max x.slots (slots xs)
    rcases ha with rfl|ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

end BSV2.RAM.Machine
