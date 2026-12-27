import BSV2.MachineCertified
import BSV2.LunaSectionMachineWordUnique

/-! Transfer an individual successful checked run to the instruction array. -/
namespace BSV2.RAM.Machine
open FiniteWords

def scalarSlots (q : Cmd) : ℕ := max q.regCount (slots (compile q)) + 1

def scalarData (q : Cmd) (bits R : ℕ) (w : WMem (2^bits)) (v : WRegs (2^bits) q) :
    Data (2^bits) R :=
  ⟨w,fun i => if h : i.val < q.regCount then v ⟨i.val,h⟩ else 0⟩

def scalarRun (q : Cmd) (bits : ℕ) (w : WMem (2^bits)) (v : WRegs (2^bits) q) :
    Data (2^bits) (scalarSlots q) := scalarData q bits _ w v

theorem scalarData_models (q : Cmd) (bits R : ℕ) (w : WMem (2^bits))
    (v : WRegs (2^bits) q) :
    Models ⟨liftMem w,liftRegs v⟩ (scalarData q bits R w v) := by
  refine ⟨fun a => liftMem_at w a,?_⟩
  intro i
  simp only [scalarData,liftRegs]
  split <;> rfl

theorem runWord_machine_in {bits R : ℕ} (hb : 0<bits) (q : Cmd)
    (w : WMem (2^bits)) (v : WRegs (2^bits) q) {tr : Trace (WMem (2^bits))}
    (hr : slots (compile q) ≤ R)
    (h : runWord q w v = some tr) :
    ∃ a ≤ 40*tr.ticks, ∃ w',
      wordArrayRun (compile q) (compile q).toArray (by simp) a
        (start (compile q) (scalarData q bits R w v)) = some (stop (compile q) w') ∧
      w'.mem = tr.out := by
  unfold runWord at h
  dsimp only at h
  split at h
  next hh =>
    cases Option.some.inj h
    have hM : 1 < 2^bits := by
      simpa only [pow_zero] using (Nat.pow_lt_pow_right (by decide : 1<2) hb)
    have hc : Cmd.Runs (liftMem w) (liftRegs v) (2^bits-1)
        (Cmd.eval (liftMem w) (liftRegs v) q).ticks
        (Cmd.eval (liftMem w) (liftRegs v) q).out q :=
      ⟨rfl,le_rfl,Nat.le_sub_one_of_lt hh.1,hh.2⟩
    obtain ⟨z,⟨a,ha,hz⟩,he⟩ := compile_ok q hM hr (scalarData_models q bits R w v) hc
    have hm : z.mem = projectMem (Cmd.eval (liftMem w) (liftRegs v) q).out := by
      funext i
      apply Fin.ext
      change (z.mem i).val = (Cmd.eval (liftMem w) (liftRegs v) q).out i.val % (2^bits)
      rw [Nat.mod_eq_of_lt (show (Cmd.eval (liftMem w) (liftRegs v) q).out i.val < 2^bits from
        (he i).trans_lt (z.mem i).isLt)]
      exact (he i).symm
    exact ⟨a,ha,z,(wordRuns_stop_unique_of_run (code:=(compile q).toArray) (by simp) hz).2.1,hm⟩
  next hh => contradiction

theorem runWord_machine {bits : ℕ} (hb : 0<bits) (q : Cmd)
    (w : WMem (2^bits)) (v : WRegs (2^bits) q) {tr : Trace (WMem (2^bits))}
    (h : runWord q w v = some tr) :
    ∃ a ≤ 40*tr.ticks, ∃ w',
      wordArrayRun (compile q) (compile q).toArray (by simp) a
        (start (compile q) (scalarRun q bits w v)) = some (stop (compile q) w') ∧
      w'.mem = tr.out := by
  have hr : slots (compile q) ≤ scalarSlots q := by unfold scalarSlots; omega
  exact runWord_machine_in hb q w v hr h

end BSV2.RAM.Machine
