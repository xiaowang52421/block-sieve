import BSV2.MachinePath
import BSV2.LunaSelectLowerCmdCode

/-! Constant-factor transfer from the source language to the finite word machine. The intermediate arguments are separated so each compiler pass can be audited independently. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

variable {R : ℕ}

def Compiles (q : Cmd) (P : List Instr) :=
  ∀ {M R t : ℕ} {m s out : Mem} {w : Data M R},
    1 < M → slots P ≤ R → Models ⟨m,s⟩ w →
    Cmd.Runs m s (M-1) t out q →
    ∃ v, Halts P (40*t) w v ∧ ∀ a : Fin M, out a.val = (v.mem a).val

def Lowers (c : Code) (P : List Instr) :=
  ∀ {s : Cfg} {v : Trace Cfg} {M : ℕ}, Exec c s v → v.peak < M → v.valid = true →
    ∃ t, t ≤ 2*v.ticks ∧ Path P M t 0 s P.length v.out

def structured (q : Cmd) := cmdCode q id q.regCount

theorem transfer {q : Cmd} (hc : CmdSpec q) (hl : Lowers (structured q) P)
    (he : ∀ M R, Simulates M R) : Compiles q P := by
  intro M R t m s out w hM hR hws h
  have ha : Agree q.regCount id s (⟨m,s⟩ : Cfg) := fun _ _ => rfl
  have hb : Below q.regCount id q.regCount := fun _ hi => hi
  obtain ⟨v,hv,hs⟩ := hc ha hb
  have hp : v.peak < M :=
    hs.peak.trans_lt (max_lt hM (h.2.2.1.trans_lt (by omega)))
  have hv' := hs.valid.trans h.2.2.2
  obtain ⟨t',ht,hpath⟩ := hl hv hp hv'
  obtain ⟨v',⟨a,ha',hs'⟩,hm⟩ := hpath.halts (he M R) hR hws
  have ht' := hs.ticks.trans (Nat.mul_le_mul_left _ h.2.1)
  refine ⟨v',⟨a,by omega,hs'⟩,fun i => ?_⟩
  exact (congrFun (hs.mem.trans h.1).symm i.val).trans (hm.1 i)

theorem Halts.mono {w v : Data M R} (h : Halts P i w v) (hle : i ≤ j) :
    Halts P j w v := by
  obtain ⟨a,ha,hv⟩ := h
  exact ⟨a,ha.trans hle,hv⟩

end BSV2.RAM.Machine
