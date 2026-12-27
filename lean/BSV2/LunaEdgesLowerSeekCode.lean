import BSV2.LunaEdgesLowerSeekLoop

namespace BSV2.RAM.Lower
open Trace

theorem seekCode_ok {d : ℕ} {base : Cfg} {bound test : Code} {a : Trace ℕ}
    {f : ℕ → Trace ℕ}
    (ha : ∃ u, Exec bound base u ∧ Sim d base a u)
    (ht : ∀ i<a.out, ∀ s, SeekFrame d base s a.out i 1 →
      ∃ u, Exec test s u ∧ Sim (d+2) s (f i) u)
    (haout : a.out ≤ a.peak) (ho : ∀ i, (f i).out ≤ (f i).peak) :
    ∃ u, Exec (seekCode d bound test) base u ∧
      Sim d base (a.bind fun k => (Trace.pay () 1 0).bind fun _ => Trace.seek f 0 k) u := by
  obtain ⟨u,hu,hus⟩ := ha
  let M := max a.peak (Trace.seek f 0 a.out).peak
  have hk : a.out ≤ M := haout.trans (le_max_left ..)
  have hp : (Trace.seek f 0 a.out).peak ≤ M := le_max_right ..
  let c₀ := u.out.set (d+1) 0
  let c₁ := c₀.set (d+2) (Op.run .lt (c₀.regs (d+1)) (c₀.regs d))
  have hstart : SeekFrame d base c₁ a.out 0 (if 0<a.out then 1 else 0) := by
    constructor
    · exact hus.mem
    · intro j hj
      have h1 : j ≠ d+1 := by omega
      have h2 : j ≠ d+2 := by omega
      simpa [c₁,c₀,Cfg.set,write,h1,h2] using hus.keep j hj
    · simp [c₁,c₀,Cfg.set,write,hus.value]
    · simp [c₁,c₀,Cfg.set,write]
    · simp [c₁,c₀,Cfg.set,write,Op.run,hus.value]
  obtain ⟨w,hw,hws⟩ := seekLoop_ok ht ho hk a.out 0 c₁ (by omega) hstart hp
  have hkeep : ∀ j < d, w.out.regs j = base.regs j :=
    fun j hj => (hws.frame.keep j hj)
  have hflag : (if 0<a.out then 1 else 0) ≤ M := by split <;> omega
  have hout := Trace.seek_le f 0 a.out
  refine ⟨_,Exec.seq hu (Exec.seq (Exec.lit u.out (d+1) 0)
    (Exec.seq (Exec.op c₀ (d+2) .lt (d+1) d) (Exec.seq hw (Exec.mov w.out d (d+1))))),?_⟩
  constructor
  · exact hws.frame.mem
  · intro j hj
    exact (Cfg.set_other w.out (by omega)).trans (hkeep j hj)
  · exact (w.out.set_same d _).trans hws.frame.index
  · change u.ticks + (1 + (1 + (w.ticks + 1))) ≤
      10 * (a.ticks + (1 + (Trace.seek f 0 a.out).ticks))
    have := hus.ticks
    have := hws.ticks
    omega
  · change max u.peak (max 0 (max
      (max (c₀.regs (d+1)) (max (c₀.regs d) (Op.run .lt (c₀.regs (d+1)) (c₀.regs d))))
      (max w.peak (w.out.regs (d+1))))) ≤ max a.peak (max 0 (Trace.seek f 0 a.out).peak)
    rw [hws.frame.index]
    simp only [c₀,Cfg.set,write,Op.run,ite_true]
    have hne : d ≠ d+1 := by omega
    simp only [hne,ite_false,hus.value]
    have := hus.peak
    have := hws.peak
    omega
  · change (u.valid && (true && (true && (w.valid && true)))) =
      (a.valid && (true && (Trace.seek f 0 a.out).valid))
    rw [hus.valid,hws.valid]
    simp

end BSV2.RAM.Lower
