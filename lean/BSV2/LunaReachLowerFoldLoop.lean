import BSV2.LunaEdgesLowerSim

/-! Counted loops use the same source steps as the prefix trace. -/
namespace BSV2.RAM.Lower
open Trace

structure FoldAt (d : ℕ) (base cur : Cfg) (k i acc : ℕ) : Prop where
  mem : cur.mem = base.mem
  keep : ∀ j < d, cur.regs j = base.regs j
  count : cur.regs d = k
  accum : cur.regs (d+1) = acc
  index : cur.regs (d+2) = i
  flag : cur.regs (d+3) = if i<k then 1 else 0

def opTrace (s : Cfg) (d : ℕ) (o : Op) (a b : ℕ) : Trace Cfg :=
  ⟨s.set d (o.run (s.regs a) (s.regs b)),o.time,
    max (s.regs a) (max (s.regs b) (o.run (s.regs a) (s.regs b))),o.legal (s.regs b)⟩

def foldBody (d : ℕ) (step : Code) : Code :=
  .seq step <| .seq (.mov (d+1) (d+3)) <|
    .seq (.lit (d+4) 1) <| .seq (.op (d+2) .add (d+2) (d+4)) (.op (d+3) .lt (d+2) d)

def foldBodyTrace (d : ℕ) (u : Trace Cfg) : Trace Cfg :=
  u.bind fun a => (pay (a.set (d+1) (a.regs (d+3))) 1 (a.regs (d+3))).bind fun b =>
    (pay (b.set (d+4) 1) 1 1).bind fun c =>
      (opTrace c (d+2) .add (d+2) (d+4)).bind fun v => opTrace v (d+3) .lt (d+2) d

theorem foldBody_exec {d : ℕ} {step : Code} {s : Cfg} {u : Trace Cfg}
    (hu : Exec step s u) : Exec (foldBody d step) s (foldBodyTrace d u) := by
  unfold foldBody foldBodyTrace
  exact Exec.seq hu (Exec.seq (Exec.mov ..) (Exec.seq (Exec.lit ..)
    (Exec.seq (Exec.op ..) (Exec.op ..))))

theorem foldBody_ok {d k i acc M : ℕ} {base s : Cfg} {u : Trace Cfg} {v : Trace ℕ}
    (hs : FoldAt d base s k i acc) (hi : i<k) (hk : k≤M)
    (hv : v.out ≤ M) (hp : v.peak ≤ M) (hu : Sim (d+3) s v u) :
    FoldAt d base (foldBodyTrace d u).out k (i+1) v.out ∧
      (foldBodyTrace d u).ticks ≤ 10*v.ticks+4 ∧
      (foldBodyTrace d u).peak ≤ M ∧ (foldBodyTrace d u).valid = v.valid := by
  have h0 : u.out.regs d = k := (hu.keep d (by omega)).trans hs.count
  have h1 : u.out.regs (d+2) = i := (hu.keep (d+2) (by omega)).trans hs.index
  have h2 : u.out.regs (d+3) = v.out := hu.value
  have h3 : u.out.mem = base.mem := hu.mem.trans hs.mem
  have h4 : ∀ j < d, u.out.regs j = base.regs j :=
    fun j hj => (hu.keep j (by omega)).trans (hs.keep j hj)
  have hm : 1 ≤ M := by omega
  have hn : i+1 ≤ M := by omega
  have hf : i+1 < k ∨ i+1 = k := by omega
  constructor
  · constructor
    · simpa [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set] using h3
    · intro j hj
      have hj1 : j ≠ d+1 := by omega
      have hj2 : j ≠ d+4 := by omega
      have hj3 : j ≠ d+2 := by omega
      have hj4 : j ≠ d+3 := by omega
      simpa [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set,write,hj1,hj2,hj3,hj4] using h4 j hj
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set,write,h0]
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set,write,h2]
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set,write,Op.run,h1]
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Cfg.set,write,Op.run,h0,h1]
  · refine ⟨?_,?_,?_⟩
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Op.time]
      have := hu.ticks
      omega
    · simp only [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Op.run,Op.time,
        Cfg.set,write]
      simp [h0,h1,h2]
      have := hu.peak.trans hp
      split <;> omega
    · simp [foldBodyTrace,Trace.bind,Trace.pay,opTrace,Op.run,Op.legal,Cfg.set,write,h0,h1,hu.valid]

end BSV2.RAM.Lower
