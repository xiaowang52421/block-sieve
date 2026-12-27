import BSV2.LunaSelectLowerCmdCode
import BSV2.LunaSpaceFiniteExpr

/-! Simulation for commands that do not introduce a loop. -/
namespace BSV2.RAM.Lower

open Trace

theorem cmdSkip : CmdSpec .skip := by
  intro ρ s c d ha hb
  refine ⟨_, Exec.lit c d 0, ?_⟩
  exact ⟨rfl,fun i hi => c.set_other (by omega),by simp [Cmd.eval, Trace.pay],by simp [Cmd.eval, Trace.pay],rfl⟩

theorem cmdStore (he : ExprRuns) (a v : Expr) : CmdSpec (.store a v) := by
  intro ρ s c d ha hb
  have ha' := ha.mono (show a.regCount ≤ (Cmd.store a v).regCount from le_max_left ..)
  have hv' := ha.mono (show v.regCount ≤ (Cmd.store a v).regCount from le_max_right ..)
  have da := hb.mono (show a.regCount ≤ (Cmd.store a v).regCount from le_max_left ..)
  have dv := hb.mono (show v.regCount ≤ (Cmd.store a v).regCount from le_max_right ..)
  obtain ⟨u,hu,su⟩ := he a ha' da
  have hv'' := hv'.keep dv su.keep
  have dv' : Below v.regCount ρ (d+1) := fun i hi => (dv i hi).trans (by omega)
  obtain ⟨w,hw,sw⟩ := he v hv'' dv'
  rw [su.mem] at sw
  have ha'' : w.out.regs d = (Expr.eval c.mem s a).out :=
    (sw.keep d (by omega)).trans su.value
  have hv'' : w.out.regs (d+1) = (Expr.eval c.mem s v).out := sw.value
  have ea := FiniteWords.expr_out_le a c.mem s
  have ev := FiniteWords.expr_out_le v c.mem s
  refine ⟨_, Exec.seq hu (Exec.seq hw (Exec.store w.out d (d+1))), ?_⟩
  constructor
  · change (w.out.put (w.out.regs d) (w.out.regs (d+1))).mem = _
    simp only [Cfg.put, ha'', hv'', sw.mem, su.mem, Cmd.eval, Trace.bind, Trace.pay]
  · intro i hi
    exact (sw.keep i (by omega)).trans (su.keep i hi)
  · change u.ticks + (w.ticks + 1) ≤ 20 * ((Expr.eval c.mem s a).ticks +
      ((Expr.eval c.mem s v).ticks + 1))
    have := su.ticks
    have := sw.ticks
    omega
  · change max u.peak (max w.peak (max (w.out.regs d) (w.out.regs (d+1)))) ≤
      max 1 (max (Expr.eval c.mem s a).peak (max (Expr.eval c.mem s v).peak 0))
    rw [ha'',hv'']
    have := su.peak
    have := sw.peak
    omega
  · change (u.valid && (w.valid && true)) =
      ((Expr.eval c.mem s a).valid && ((Expr.eval c.mem s v).valid && true))
    rw [su.valid, sw.valid]

theorem cmdSeq {a b : Cmd} (ha : CmdSpec a) (hb : CmdSpec b) : CmdSpec (.seq a b) := by
  intro ρ s c d hρ hd
  have ha' := hρ.mono (show a.regCount ≤ (Cmd.seq a b).regCount from le_max_left ..)
  have hb' := hρ.mono (show b.regCount ≤ (Cmd.seq a b).regCount from le_max_right ..)
  have da := hd.mono (show a.regCount ≤ (Cmd.seq a b).regCount from le_max_left ..)
  have db := hd.mono (show b.regCount ≤ (Cmd.seq a b).regCount from le_max_right ..)
  obtain ⟨u,hu,su⟩ := ha ha' da
  obtain ⟨v,hv,sv⟩ := hb (hb'.keep db su.keep) db
  rw [su.mem] at sv
  refine ⟨_, Exec.seq hu hv, ?_⟩
  constructor
  · change v.out.mem = _
    simpa only [Cmd.eval, Trace.bind] using sv.mem
  · intro i hi
    exact (sv.keep i hi).trans (su.keep i hi)
  · change u.ticks + v.ticks ≤ 20 * ((Cmd.eval c.mem s a).ticks + (Cmd.eval (Cmd.eval c.mem s a).out s b).ticks)
    have := su.ticks
    have := sv.ticks
    rw [Nat.mul_add]
    omega
  · change max u.peak v.peak ≤ max 1 (max (Cmd.eval c.mem s a).peak (Cmd.eval (Cmd.eval c.mem s a).out s b).peak)
    have := su.peak
    have := sv.peak
    omega
  · change (u.valid && v.valid) = ((Cmd.eval c.mem s a).valid && (Cmd.eval (Cmd.eval c.mem s a).out s b).valid)
    rw [su.valid,sv.valid]

end BSV2.RAM.Lower


