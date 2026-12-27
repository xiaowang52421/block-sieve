import BSV2.LunaSelectLowerCmdBasic

/-! Lexical scope and conditional commands. -/
namespace BSV2.RAM.Lower

open Trace

theorem cmdBranch (he : ExprRuns) {b e : Cmd} (hb : CmdSpec b) (he' : CmdSpec e)
    (a : Expr) : CmdSpec (.branch a b e) := by
  intro ρ s c d hρ hd
  have ha := hρ.mono (show a.regCount ≤ (Cmd.branch a b e).regCount from le_max_left ..)
  have hb₀ := hρ.mono (show b.regCount ≤ (Cmd.branch a b e).regCount from
    (le_max_left ..).trans (le_max_right ..))
  have he₀ := hρ.mono (show e.regCount ≤ (Cmd.branch a b e).regCount from
    (le_max_right ..).trans (le_max_right ..))
  have da := hd.mono (show a.regCount ≤ (Cmd.branch a b e).regCount from le_max_left ..)
  have db := hd.mono (show b.regCount ≤ (Cmd.branch a b e).regCount from
    (le_max_left ..).trans (le_max_right ..))
  have de := hd.mono (show e.regCount ≤ (Cmd.branch a b e).regCount from
    (le_max_right ..).trans (le_max_right ..))
  obtain ⟨u,hu,su⟩ := he a ha da
  have hx := FiniteWords.expr_out_le a c.mem s
  by_cases hz : (Expr.eval c.mem s a).out = 0
  · obtain ⟨v,hv,sv⟩ := he' (he₀.keep de su.keep) de
    rw [su.mem] at sv
    have hz' : u.out.regs d = 0 := su.value.trans hz
    refine ⟨_, Exec.seq hu (Exec.no hz' hv), ?_⟩
    constructor
    · change v.out.mem = _
      simpa only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte] using sv.mem
    · intro j hj
      exact (sv.keep j hj).trans (su.keep j hj)
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      have := su.ticks
      have := sv.ticks
      omega
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      have := su.peak
      have := sv.peak
      rw [su.value]
      omega
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      rw [su.valid,sv.valid]
      simp
  · obtain ⟨v,hv,sv⟩ := hb (hb₀.keep db su.keep) db
    rw [su.mem] at sv
    have hz' : u.out.regs d ≠ 0 := fun h => hz (su.value.symm.trans h)
    refine ⟨_, Exec.seq hu (Exec.yes hz' hv), ?_⟩
    constructor
    · change v.out.mem = _
      simpa only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte] using sv.mem
    · intro j hj
      exact (sv.keep j hj).trans (su.keep j hj)
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      have := su.ticks
      have := sv.ticks
      omega
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      have := su.peak
      have := sv.peak
      rw [su.value]
      omega
    · simp only [Cmd.eval, Trace.bind, Trace.pay, hz, ↓reduceIte, pre]
      rw [su.valid,sv.valid]
      simp

theorem cmdSave (he : ExprRuns) {b : Cmd} (hb : CmdSpec b) (a : Expr) :
    CmdSpec (.save a b) := by
  intro ρ s c d hρ hd
  have ha := hρ.mono (show a.regCount ≤ (Cmd.save a b).regCount from le_max_left ..)
  have da := hd.mono (show a.regCount ≤ (Cmd.save a b).regCount from le_max_left ..)
  have hb' : Agree (b.regCount-1) ρ s c :=
    hρ.mono (show b.regCount-1 ≤ (Cmd.save a b).regCount from le_max_right ..)
  have db : Below (b.regCount-1) ρ d :=
    hd.mono (show b.regCount-1 ≤ (Cmd.save a b).regCount from le_max_right ..)
  obtain ⟨u,hu,su⟩ := he a ha da
  have hρ' := (hb'.keep db su.keep).push su.value
  have db' : Below (b.regCount-1) ρ (d+1) := fun i hi => (db i hi).trans (by omega)
  have hd' : Below b.regCount (push ρ d) (d+1) :=
    ((db'.push (show d < d+1 by omega)).mono (show b.regCount ≤ (b.regCount-1)+1 by omega))
  obtain ⟨v,hv,sv⟩ := hb (hρ'.mono (show b.regCount ≤ (b.regCount-1)+1 by omega)) hd'
  rw [su.mem] at sv
  refine ⟨_, Exec.seq hu hv, ?_⟩
  constructor
  · change v.out.mem = _
    simpa only [Cmd.eval, Trace.bind, Trace.pay] using sv.mem
  · intro j hj
    exact (sv.keep j (by omega)).trans (su.keep j hj)
  · simp only [Cmd.eval, Trace.bind, Trace.pay]
    have := su.ticks
    have := sv.ticks
    omega
  · simp only [Cmd.eval, Trace.bind, Trace.pay]
    have := su.peak
    have := sv.peak
    omega
  · simp only [Cmd.eval, Trace.bind, Trace.pay]
    rw [su.valid,sv.valid]
    simp

end BSV2.RAM.Lower


