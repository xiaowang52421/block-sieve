import BSV2.LunaEdgesLowerSim

namespace BSV2.RAM.Lower

structure SeekFrame (d : ℕ) (base cur : Cfg) (k i flag : ℕ) : Prop where
  mem : cur.mem = base.mem
  keep : ∀ j < d, cur.regs j = base.regs j
  count : cur.regs d = k
  index : cur.regs (d+1) = i
  flag : cur.regs (d+2) = flag

def seekOpTrace (s : Cfg) (d : ℕ) (o : Op) (a b : ℕ) : Trace Cfg :=
  ⟨s.set d (o.run (s.regs a) (s.regs b)),o.time,
    max (s.regs a) (max (s.regs b) (o.run (s.regs a) (s.regs b))),o.legal (s.regs b)⟩

def seekIncTrace (d : ℕ) (s : Cfg) : Trace Cfg :=
  (Trace.pay (s.set (d+3) 1) 1 1).bind fun a =>
    (seekOpTrace a (d+1) .add (d+1) (d+3)).bind fun b =>
      seekOpTrace b (d+2) .lt (d+1) d

def seekBody (d : ℕ) (test : Code) : Code :=
  .seq test (.branch (d+2)
    (.seq (.lit (d+3) 1) <| .seq (.op (d+1) .add (d+1) (d+3))
      (.op (d+2) .lt (d+1) d)) (.lit (d+2) 0))

def seekBodyTrace (d : ℕ) (v : Trace Cfg) : Trace Cfg :=
  v.bind fun _ =>
    if v.out.regs (d+2) = 0 then
      pre 1 (v.out.regs (d+2)) (Trace.pay (v.out.set (d+2) 0) 1 0)
    else pre 1 (v.out.regs (d+2)) (seekIncTrace d v.out)

theorem seekBody_exec {d : ℕ} {test : Code} {s : Cfg} {v : Trace Cfg}
    (h : Exec test s v) : Exec (seekBody d test) s (seekBodyTrace d v) := by
  unfold seekBody seekBodyTrace
  by_cases hz : v.out.regs (d+2) = 0
  · simp only [hz,ite_true]
    have hx : Exec (seekBody d test) s (v.bind fun _ =>
        pre 1 (v.out.regs (d+2)) (Trace.pay (v.out.set (d+2) 0) 1 0)) :=
      Exec.seq h (Exec.no hz (Exec.lit ..))
    simpa only [seekBody,hz] using hx
  · simp only [hz,ite_false]
    exact Exec.seq h (Exec.yes hz (Exec.seq (Exec.lit ..) (Exec.seq (Exec.op ..) (Exec.op ..))))

theorem seekBody_ok {d k i M : ℕ} {base s : Cfg} {x : Trace ℕ} {v : Trace Cfg}
    (hs : SeekFrame d base s k i 1) (hi : i<k) (hk : k≤M)
    (ho : x.out≤x.peak) (hp : x.peak≤M) (hv : Sim (d+2) s x v) :
    SeekFrame d base (seekBodyTrace d v).out k
        (if x.out=0 then i else i+1) (if x.out=0 then 0 else if i+1<k then 1 else 0) ∧
      (seekBodyTrace d v).ticks ≤ 10*x.ticks+4 ∧
      (seekBodyTrace d v).peak ≤ M ∧ (seekBodyTrace d v).valid = x.valid := by
  have h0 : v.out.regs d = k := (hv.keep d (by omega)).trans hs.count
  have h1 : v.out.regs (d+1) = i := (hv.keep (d+1) (by omega)).trans hs.index
  have h2 : v.out.regs (d+2) = x.out := hv.value
  have h3 : v.out.mem = base.mem := hv.mem.trans hs.mem
  have h4 : ∀ j < d, v.out.regs j = base.regs j :=
    fun j hj => (hv.keep j (by omega)).trans (hs.keep j hj)
  have hm : 1 ≤ M := by omega
  have hn : i+1 ≤ M := by omega
  by_cases hz : x.out=0
  · simp only [hz,ite_true]
    constructor
    · constructor
      · simpa [seekBodyTrace,Trace.bind,pre,Trace.pay,Cfg.set,h2,hz] using h3
      · intro j hj
        have hj' : j ≠ d+2 := by omega
        simpa [seekBodyTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,h2,hz,hj'] using h4 j hj
      · simp [seekBodyTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,h2,hz,h0]
      · simp [seekBodyTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,h2,hz,h1]
      · simp [seekBodyTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,h2,hz]
    · refine ⟨?_,?_,?_⟩
      · simp [seekBodyTrace,Trace.bind,pre,Trace.pay,h2,hz]
        have ht := hv.ticks
        omega
      · simp [seekBodyTrace,Trace.bind,pre,Trace.pay,h2,hz]
        have hp' := hv.peak.trans hp
        omega
      · simpa [seekBodyTrace,Trace.bind,pre,Trace.pay,h2,hz] using hv.valid
  · simp only [hz,ite_false]
    constructor
    · constructor
      · simpa [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Cfg.set,h2,hz]
          using h3
      · intro j hj
        have hj1 : j ≠ d+1 := by omega
        have hj2 : j ≠ d+2 := by omega
        have hj3 : j ≠ d+3 := by omega
        simpa [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,
          Op.run,h2,hz,hj1,hj2,hj3] using h4 j hj
      · simp [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,
          Op.run,h0,h1,h2,hz]
      · simp [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,
          Op.run,h0,h1,h2,hz]
      · simp [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Cfg.set,write,
          Op.run,h0,h1,h2,hz]
    · refine ⟨?_,?_,?_⟩
      · simp [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Op.time,Op.legal,
          Op.run,Cfg.set,write,h0,h1,h2,hz]
        have ht := hv.ticks
        omega
      · simp [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Op.time,Op.legal,
          Op.run,Cfg.set,write,h0,h1,h2,hz]
        have hp' := hv.peak.trans hp
        split <;> omega
      · simpa [seekBodyTrace,seekIncTrace,seekOpTrace,Trace.bind,pre,Trace.pay,Op.time,Op.legal,
          Op.run,Cfg.set,write,h0,h1,h2,hz] using hv.valid

end BSV2.RAM.Lower

