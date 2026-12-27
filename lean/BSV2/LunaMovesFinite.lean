import BSV2.LunaSpaceFiniteHeap
import BSV2.LunaMovesStaticCmd

/-! A checked word machine on finite memories and finite initial registers.
The execution is extracted from the evaluator, with overflow and division
errors rejected. Successful executions preserve the evaluator's trace. -/
namespace BSV2.RAM.FiniteWords
open Trace
variable {M : ℕ}

abbrev WMem (M : ℕ) := Fin M → Fin M
abbrev WRegs (M : ℕ) (q : Cmd) := Fin q.regCount → Fin M

def liftMem (w : WMem M) : Mem := fun a =>
  if h : a < M then (w ⟨a,h⟩).val else 0

def projectMem [NeZero M] (m : Mem) : WMem M := fun a => Fin.ofNat M (m a.val)

def liftRegs {q : Cmd} (v : WRegs M q) : Mem := fun i =>
  if h : i < q.regCount then (v ⟨i,h⟩).val else 0

def projectRegs [NeZero M] (q : Cmd) (s : Mem) : WRegs M q := fun i => Fin.ofNat M (s i.val)

theorem liftMem_at (w : WMem M) (a : Fin M) : liftMem w a.val = (w a).val := by
  simp [liftMem,a.isLt]

theorem liftMem_bound (w : WMem M) (a : ℕ) : liftMem w a ≤ M-1 := by
  unfold liftMem
  split
  · exact Nat.le_sub_one_of_lt (Fin.isLt _)
  · exact Nat.zero_le _

theorem project_lift [NeZero M] (w : WMem M) : projectMem (liftMem w) = w := by
  funext a
  apply Fin.ext
  simp only [projectMem,liftMem_at,Fin.val_ofNat,Nat.mod_eq_of_lt (w a).isLt]

theorem lift_project_at [NeZero M] (m : Mem) {a : ℕ} (ha : a < M) (hm : m a < M) :
    liftMem (projectMem (M:=M) m) a = m a := by
  simp [liftMem,ha,projectMem,Fin.val_ofNat,Nat.mod_eq_of_lt hm]

theorem lift_project_regs [NeZero M] {q : Cmd} (s : Mem)
    (hs : ∀ i < q.regCount, s i < M) :
    RegAgree q.regCount s (liftRegs (projectRegs (M:=M) q s)) := by
  intro i hi
  simp [liftRegs,hi,projectRegs,Fin.val_ofNat,Nat.mod_eq_of_lt (hs i hi)]

/-- The guard checks the actual trace, so successful runs use only words
representable in the finite memory. No correctness contract defines this run. -/
def runWord [NeZero M] (q : Cmd) (w : WMem M) (v : WRegs M q) : Option (Trace (WMem M)) :=
  let t := Cmd.eval (liftMem w) (liftRegs v) q
  if t.peak < M ∧ t.valid = true then
    some ⟨projectMem t.out,t.ticks,t.peak,t.valid⟩
  else none

/-- Any natural-number completion with the same finite cells and live
register prefix has the same successful execution and output words. -/
theorem runWord_of_eval [NeZero M] (q : Cmd) (w : WMem M) (v : WRegs M q)
    (m s : Mem) (hm : Agree (M-1) m (liftMem w))
    (hs : RegAgree q.regCount s (liftRegs v))
    (hp : (Cmd.eval m s q).peak < M) (hv : (Cmd.eval m s q).valid = true) :
    ∃ out : WMem M,
      runWord q w v = some ⟨out,(Cmd.eval m s q).ticks,(Cmd.eval m s q).peak,true⟩ ∧
      ∀ a : Fin M, (out a).val = (Cmd.eval m s q).out a.val := by
  have he := Cmd.eval_regAgree q m s (liftRegs v) hs
  have hs' : Sim (Agree (M-1)) (Cmd.eval m s q) (Cmd.eval (liftMem w) (liftRegs v) q) := by
    rw [he]
    exact cmd_sim q m (liftMem w) (liftRegs v) hm (by rw [← he]; omega)
  have hp' : (Cmd.eval (liftMem w) (liftRegs v) q).peak < M := by
    rw [← hs'.2.2.1]
    exact hp
  have hv' : (Cmd.eval (liftMem w) (liftRegs v) q).valid = true := hs'.2.2.2.symm.trans hv
  have hh : Heap (M-1) (liftMem w) (Cmd.eval (liftMem w) (liftRegs v) q).out :=
    cmd_heap q (liftMem w) (liftMem w) (liftRegs v)
      ⟨fun a _ => liftMem_bound w a,fun _ _ => rfl⟩ (by omega)
  refine ⟨projectMem (Cmd.eval (liftMem w) (liftRegs v) q).out,?_,?_⟩
  · simp only [runWord,← hs'.2.1,← hs'.2.2.1,← hs'.2.2.2,hp,hv,and_self,ite_true]
  · intro a
    have ha : a.val ≤ M-1 := by have := a.isLt; omega
    have hv'' : (Cmd.eval (liftMem w) (liftRegs v) q).out a.val < M :=
      lt_of_le_of_lt (hh.1 _ ha) (by have := NeZero.pos M; omega)
    simp only [projectMem,Fin.val_ofNat,Nat.mod_eq_of_lt hv'']
    exact (hs'.1 _ ha).symm

end BSV2.RAM.FiniteWords

