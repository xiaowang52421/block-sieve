import BSV2.LunaEdgesLowerExprCode
import BSV2.LunaMovesStaticRegs
import BSV2.LunaSpaceFiniteExpr

namespace BSV2.RAM.Lower

def Spec (e : Expr) : Prop :=
  ∀ {ρ s : Mem} {c : Cfg} {d : ℕ}, Agree e.regCount ρ s c → Below e.regCount ρ d →
    ∃ u, Exec (exprCode e ρ d) c u ∧ Sim d c (Expr.eval c.mem s e) u

theorem lit_spec (x : ℕ) : Spec (.lit x) := by
  intro ρ s c d ha hb
  refine ⟨_, Exec.lit c d x, ?_⟩
  exact ⟨rfl,fun i hi => c.set_other (by omega),c.set_same d x,
    by change 1 ≤ 10*1; omega,le_rfl,rfl⟩

theorem reg_spec (i : ℕ) : Spec (.reg i) := by
  intro ρ s c d ha hb
  have hi : i < (Expr.reg i).regCount := by simp [Expr.regCount]
  have hs := ha i hi
  refine ⟨_, Exec.mov c d (ρ i), ?_⟩
  exact ⟨rfl,fun j hj => c.set_other (by omega),
    by change (c.set d (c.regs (ρ i))).regs d = s i; rw [Cfg.set_same,hs],
    by change 1 ≤ 10*1; omega,by change c.regs (ρ i) ≤ s i; rw [hs],
    rfl⟩

theorem load_spec {a : Expr} (ha : Spec a) : Spec (.load a) := by
  intro ρ s c d hm hb
  obtain ⟨u,he,hu⟩ := ha (ρ:=ρ) (s:=s) (c:=c) (d:=d) hm hb
  have hv := FiniteWords.expr_out_le a c.mem s
  refine ⟨_, Exec.seq he (Exec.load u.out d d), ?_⟩
  constructor
  · exact hu.mem
  · intro i hi
    exact (Cfg.set_other u.out (by omega)).trans (hu.keep i hi)
  · change (u.out.set d (u.out.mem (u.out.regs d))).regs d =
      c.mem (Expr.eval c.mem s a).out
    rw [Cfg.set_same,hu.value,hu.mem]
  · change u.ticks + 1 ≤ 10 * ((Expr.eval c.mem s a).ticks + 1)
    have := hu.ticks
    omega
  · change max u.peak (max (u.out.regs d) (u.out.mem (u.out.regs d))) ≤
      max (Expr.eval c.mem s a).peak (c.mem (Expr.eval c.mem s a).out)
    rw [hu.value,hu.mem]
    have := hu.peak
    omega
  · change (u.valid && true) = ((Expr.eval c.mem s a).valid && true)
    rw [hu.valid]

theorem op_spec (o : Op) {a b : Expr} (ha : Spec a) (hb : Spec b) :
    Spec (.op o a b) := by
  intro ρ s c d hm hd
  have hma := hm.mono (show a.regCount ≤ (Expr.op o a b).regCount from le_max_left ..)
  have hmb := hm.mono (show b.regCount ≤ (Expr.op o a b).regCount from le_max_right ..)
  have hda := hd.mono (show a.regCount ≤ (Expr.op o a b).regCount from le_max_left ..)
  have hdb := hd.mono (show b.regCount ≤ (Expr.op o a b).regCount from le_max_right ..)
  obtain ⟨u,he,hu⟩ := ha hma hda
  have hmb' := hmb.keep hdb hu.keep
  have hdb' : Below b.regCount ρ (d+1) := fun i hi => by have := hdb i hi; omega
  obtain ⟨v,hf,hv⟩ := hb hmb' hdb'
  rw [hu.mem] at hv
  have hx : v.out.regs d = (Expr.eval c.mem s a).out :=
    (hv.keep d (by omega)).trans hu.value
  have hy := hv.value
  have hxa := FiniteWords.expr_out_le a c.mem s
  have hyb := FiniteWords.expr_out_le b c.mem s
  refine ⟨_, Exec.seq he (Exec.seq hf (Exec.op v.out d o d (d+1))), ?_⟩
  constructor
  · exact hv.mem.trans hu.mem
  · intro i hi
    exact ((Cfg.set_other v.out (by omega)).trans (hv.keep i (by omega))).trans (hu.keep i hi)
  · change (v.out.set d (o.run (v.out.regs d) (v.out.regs (d+1)))).regs d =
      o.run (Expr.eval c.mem s a).out (Expr.eval c.mem s b).out
    rw [Cfg.set_same,hx,hy]
  · change u.ticks + (v.ticks + o.time) ≤
      10 * ((Expr.eval c.mem s a).ticks + ((Expr.eval c.mem s b).ticks + o.time))
    have := hu.ticks
    have := hv.ticks
    omega
  · change max u.peak (max v.peak (max (v.out.regs d)
        (max (v.out.regs (d+1)) (o.run (v.out.regs d) (v.out.regs (d+1)))))) ≤
      max (Expr.eval c.mem s a).peak (max (Expr.eval c.mem s b).peak
        (o.run (Expr.eval c.mem s a).out (Expr.eval c.mem s b).out))
    rw [hx,hy]
    have := hu.peak
    have := hv.peak
    omega
  · change (u.valid && (v.valid && o.legal (v.out.regs (d+1)))) =
      ((Expr.eval c.mem s a).valid && ((Expr.eval c.mem s b).valid &&
        o.legal (Expr.eval c.mem s b).out))
    rw [hu.valid,hv.valid,hy]

theorem Sim.guarded {d : ℕ} {c : Cfg} {x y : Trace ℕ} {u v : Trace Cfg}
    (hu : Sim d c x u) (hv : Sim d u.out y v) (hx : x.out ≤ x.peak) :
    Sim d c (x.bind fun _ => (Trace.pay () 1 0).bind fun _ => y)
      (u.bind fun _ => pre 1 (u.out.regs d) v) := by
  constructor
  · exact hv.mem.trans hu.mem
  · exact fun i hi => (hv.keep i hi).trans (hu.keep i hi)
  · exact hv.value
  · change u.ticks + (1 + v.ticks) ≤ 10 * (x.ticks + (1 + y.ticks))
    have := hu.ticks
    have := hv.ticks
    omega
  · change max u.peak (max (u.out.regs d) v.peak) ≤ max x.peak (max 0 y.peak)
    rw [hu.value]
    have := hu.peak
    have := hv.peak
    omega
  · change (u.valid && v.valid) = (x.valid && (true && y.valid))
    rw [hu.valid,hv.valid]
    simp

theorem branch_spec {t y n : Expr} (ht : Spec t) (hy : Spec y) (hn : Spec n) :
    Spec (.branch t y n) := by
  intro ρ s c d hm hd
  have hmt := hm.mono (show t.regCount ≤ (Expr.branch t y n).regCount from le_max_left ..)
  have hmy := hm.mono (show y.regCount ≤ (Expr.branch t y n).regCount from
    (le_max_left ..).trans (le_max_right ..))
  have hmn := hm.mono (show n.regCount ≤ (Expr.branch t y n).regCount from
    (le_max_right ..).trans (le_max_right ..))
  have hdt := hd.mono (show t.regCount ≤ (Expr.branch t y n).regCount from le_max_left ..)
  have hdy := hd.mono (show y.regCount ≤ (Expr.branch t y n).regCount from
    (le_max_left ..).trans (le_max_right ..))
  have hdn := hd.mono (show n.regCount ≤ (Expr.branch t y n).regCount from
    (le_max_right ..).trans (le_max_right ..))
  obtain ⟨u,he,hu⟩ := ht hmt hdt
  have hx := FiniteWords.expr_out_le t c.mem s
  by_cases hz : (Expr.eval c.mem s t).out = 0
  · obtain ⟨v,hf,hv⟩ := hn (hmn.keep hdn hu.keep) (show Below n.regCount ρ d from hdn)
    rw [hu.mem] at hv
    have hz' : u.out.regs d = 0 := hu.value.trans hz
    refine ⟨_, Exec.seq he (Exec.no hz' hf), ?_⟩
    have hs : Expr.eval c.mem s (.branch t y n) =
        (Expr.eval c.mem s t).bind (fun _ => (Trace.pay () 1 0).bind fun _ =>
          Expr.eval c.mem s n) := by
      simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_true]
    rw [hs]
    exact hu.guarded hv hx
  · obtain ⟨v,hf,hv⟩ := hy (hmy.keep hdy hu.keep) (show Below y.regCount ρ d from hdy)
    rw [hu.mem] at hv
    have hz' : u.out.regs d ≠ 0 := fun h => hz (hu.value.symm.trans h)
    refine ⟨_, Exec.seq he (Exec.yes hz' hf), ?_⟩
    have hs : Expr.eval c.mem s (.branch t y n) =
        (Expr.eval c.mem s t).bind (fun _ => (Trace.pay () 1 0).bind fun _ =>
          Expr.eval c.mem s y) := by
      simp only [Expr.eval,Trace.bind,Trace.pay,hz,ite_false]
    rw [hs]
    exact hu.guarded hv hx

theorem save_spec {a b : Expr} (ha : Spec a) (hb : Spec b) : Spec (.save a b) := by
  intro ρ s c d hm hd
  have hma := hm.mono (show a.regCount ≤ (Expr.save a b).regCount from le_max_left ..)
  have hda := hd.mono (show a.regCount ≤ (Expr.save a b).regCount from le_max_left ..)
  have hmb := hm.mono (show b.regCount-1 ≤ (Expr.save a b).regCount from le_max_right ..)
  have hdb := hd.mono (show b.regCount-1 ≤ (Expr.save a b).regCount from le_max_right ..)
  obtain ⟨u,he,hu⟩ := ha hma hda
  have hmb' : Agree b.regCount (BSV2.RAM.push ρ d)
      (BSV2.RAM.push s (Expr.eval c.mem s a).out) u.out := by
    have hh := (hmb.keep hdb hu.keep).push hu.value
    exact hh.mono (by omega)
  have hdb' : Below b.regCount (BSV2.RAM.push ρ d) (d+1) := by
    intro i hi
    cases i with
    | zero => change d < d+1; omega
    | succ i => exact Nat.lt_succ_of_lt (hdb i (by omega))
  obtain ⟨v,hf,hv⟩ := hb hmb' hdb'
  rw [hu.mem] at hv
  have hx := FiniteWords.expr_out_le b c.mem (BSV2.RAM.push s (Expr.eval c.mem s a).out)
  refine ⟨_, Exec.seq he (Exec.seq hf (Exec.mov v.out d (d+1))), ?_⟩
  constructor
  · exact hv.mem.trans hu.mem
  · intro i hi
    exact ((Cfg.set_other v.out (by omega)).trans (hv.keep i (by omega))).trans (hu.keep i hi)
  · exact (v.out.set_same d (v.out.regs (d+1))).trans hv.value
  · change u.ticks + (v.ticks + 1) ≤
      10 * ((Expr.eval c.mem s a).ticks +
        (1 + (Expr.eval c.mem (BSV2.RAM.push s (Expr.eval c.mem s a).out) b).ticks))
    have := hu.ticks
    have := hv.ticks
    omega
  · change max u.peak (max v.peak (v.out.regs (d+1))) ≤
      max (Expr.eval c.mem s a).peak
        (max 0 (Expr.eval c.mem (BSV2.RAM.push s (Expr.eval c.mem s a).out) b).peak)
    rw [hv.value]
    have := hu.peak
    have := hv.peak
    omega
  · change (u.valid && (v.valid && true)) =
      ((Expr.eval c.mem s a).valid &&
        (true && (Expr.eval c.mem (BSV2.RAM.push s (Expr.eval c.mem s a).out) b).valid))
    rw [hu.valid,hv.valid]
    simp

end BSV2.RAM.Lower

