import BSV2.LunaSelectLowerCmdScope

/-! Simulation of counted command repetition. -/
namespace BSV2.RAM.Lower

open Trace

theorem expr_ticks_pos (e : Expr) (m s : Mem) : 0 < (Expr.eval m s e).ticks := by
  induction e generalizing s with
  | lit | reg => exact Nat.zero_lt_one
  | load a ih =>
    have h := ih s
    simp only [Expr.eval, Trace.bind, Trace.pay]
    omega
  | op o a b ia ib =>
    have h := ia s
    simp only [Expr.eval, Trace.bind]
    omega
  | branch a b c ia ib ic =>
    have h := ia s
    simp only [Expr.eval, Trace.bind, Trace.pay]
    omega
  | save a b ia ib =>
    have h := ia s
    simp only [Expr.eval, Trace.bind, Trace.pay]
    omega
  | fold a b c ia ib ic =>
    have h := ia s
    simp only [Expr.eval, Trace.bind]
    omega
  | seek a b ia ib =>
    have h := ia s
    simp only [Expr.eval, Trace.bind, Trace.pay]
    omega

theorem cmdRepeat (he : ExprRuns) {b : Cmd} (hb : CmdSpec b) (a : Expr) :
    CmdSpec (.repeatN a b) := by
  intro ρ s c d hρ hd
  have ha := hρ.mono (show a.regCount ≤ (Cmd.repeatN a b).regCount from le_max_left ..)
  have da := hd.mono (show a.regCount ≤ (Cmd.repeatN a b).regCount from le_max_left ..)
  have hb' : Agree (b.regCount-1) ρ s c :=
    hρ.mono (show b.regCount-1 ≤ (Cmd.repeatN a b).regCount from le_max_right ..)
  have db : Below (b.regCount-1) ρ d :=
    hd.mono (show b.regCount-1 ≤ (Cmd.repeatN a b).regCount from le_max_right ..)
  obtain ⟨u,hu,su⟩ := he a ha da
  let k := (Expr.eval c.mem s a).out
  let f : ℕ → Mem → Trace Mem := fun i m => Cmd.eval m (push s i) b
  let q := u.out.set (d+1) 0
  have hbase (j : ℕ) (hj : j < d) : q.regs j = u.out.regs j :=
    u.out.set_other (by omega)
  have hbody : BodyRunAt d 20 (cmdCode b (push ρ (d+1)) (d+2)) f u.out.regs := by
    intro v i hv hi
    have hr : Agree (b.regCount-1) ρ s v := fun j hj =>
      (hv (ρ j) (db j hj)).trans ((su.keep _ (db j hj)).trans (hb' j hj))
    have hr' := hr.push hi
    have db' : Below (b.regCount-1) ρ (d+2) := fun j hj => (db j hj).trans (by omega)
    have hd' : Below b.regCount (push ρ (d+1)) (d+2) :=
      (db'.push (show d+1 < d+2 by omega)).mono
        (show b.regCount ≤ (b.regCount-1)+1 by omega)
    obtain ⟨t,ht,st⟩ := hb (hr'.mono (show b.regCount ≤ (b.regCount-1)+1 by omega)) hd'
    exact ⟨t,ht,st.mem,st.keep,st.ticks,st.peak,st.valid⟩
  have hn : q.regs d = k := (u.out.set_other (show d ≠ d+1 by omega)).trans su.value
  have hi : q.regs (d+1) = 0 := u.out.set_same _ _
  obtain ⟨w,hw,hm,hr,ht,hp,hv⟩ := count_exec_at (by decide : 2 ≤ 20) hbody k 0 q hn hi hbase
  have hm' : q.mem = c.mem := su.mem
  have hloop := loop_forward_zero f c.mem k
  have hm'' : w.out.mem = (Trace.loop f c.mem k).out := by
    rw [hloop]
    simpa only [Trace.bind, Trace.pay, hm'] using hm
  have hpeak : w.peak ≤ max 1 (Trace.loop f c.mem k).peak := by
    rw [hloop]
    simpa only [Trace.bind, Trace.pay, max_eq_right (Nat.zero_le _), hm'] using hp
  have htime : w.ticks ≤ 20 * (Trace.loop f c.mem k).ticks := by
    rw [hloop]
    simp only [Trace.bind, Trace.pay]
    rw [hm'] at ht
    omega
  have hvalid : w.valid = (Trace.loop f c.mem k).valid := by
    rw [hloop]
    simpa only [Trace.bind, Trace.pay, Bool.true_and, hm'] using hv
  refine ⟨_, Exec.seq hu (Exec.seq (Exec.lit u.out (d+1) 0) hw), ?_⟩
  constructor
  · exact hm''
  · intro j hj
    exact (hr j hj).trans ((hbase j hj).trans (su.keep j hj))
  · change u.ticks + (1 + w.ticks) ≤
      20 * ((Expr.eval c.mem s a).ticks + (Trace.loop f c.mem k).ticks)
    have := su.ticks
    have := htime
    have := expr_ticks_pos a c.mem s
    rw [Nat.mul_add]
    omega
  · change max u.peak (max 0 w.peak) ≤
      max 1 (max (Expr.eval c.mem s a).peak (Trace.loop f c.mem k).peak)
    have := su.peak
    omega
  · change (u.valid && (true && w.valid)) =
      ((Expr.eval c.mem s a).valid && (Trace.loop f c.mem k).valid)
    rw [su.valid,hvalid]
    simp

end BSV2.RAM.Lower


