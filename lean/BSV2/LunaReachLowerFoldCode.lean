import BSV2.LunaReachLowerFold

/-! Compile the counted expression after simulating its three subexpressions. -/
namespace BSV2.RAM.Lower
open Trace

def foldHead (d : ℕ) (s : Cfg) : Cfg :=
  (s.set (d+2) 0).set (d+3) (Op.run .lt 0 (s.regs d))

def foldCodeTrace (d : ℕ) (u v w : Trace Cfg) : Trace Cfg :=
  u.bind fun _ => v.bind fun b =>
    (pay (b.set (d+2) 0) 1 0).bind fun c =>
      (opTrace c (d+3) .lt (d+2) d).bind fun _ =>
        w.bind fun e => pay (e.set d (e.regs (d+1))) 1 (e.regs (d+1))

theorem foldHead_out (d : ℕ) (s : Cfg) :
    (opTrace (s.set (d+2) 0) (d+3) .lt (d+2) d).out = foldHead d s := by
  simp [opTrace,foldHead,Cfg.set,write]

theorem foldHead_peak {d M : ℕ} {s : Cfg} (h : s.regs d ≤ M) :
    (opTrace (s.set (d+2) 0) (d+3) .lt (d+2) d).peak ≤ M := by
  simp [opTrace,Op.run,Cfg.set,write]
  split <;> omega

theorem foldHead_at {d k z : ℕ} {base s : Cfg} (hm : s.mem=base.mem)
    (hk : ∀ j < d, s.regs j = base.regs j) (hc : s.regs d=k)
    (hz : s.regs (d+1)=z) : FoldAt d base (foldHead d s) k 0 z := by
  constructor
  · exact hm
  · intro j hj
    have h1 : j ≠ d+2 := by omega
    have h2 : j ≠ d+3 := by omega
    simpa [foldHead,Cfg.set,write,h1,h2] using hk j hj
  · simp [foldHead,Cfg.set,write,hc]
  · simp [foldHead,Cfg.set,write,hz]
  · simp [foldHead,Cfg.set,write]
  · simp [foldHead,Cfg.set,write,Op.run,hc]

theorem foldCode_exec {d : ℕ} {count init step : Code} {s : Cfg} {u v w : Trace Cfg}
    (hu : Exec count s u) (hv : Exec init u.out v)
    (hw : Exec (.loop (d+3) (foldBody d step)) (foldHead d v.out) w) :
    Exec (foldCode d count init step) s (foldCodeTrace d u v w) := by
  unfold foldCode foldCodeTrace
  change Exec (.seq count <| .seq init <| .seq (.lit (d+2) 0) <|
    .seq (.op (d+3) .lt (d+2) d) <|
    .seq (.loop (d+3) (foldBody d step)) (.mov d (d+1))) s _
  apply Exec.seq hu
  apply Exec.seq hv
  apply Exec.seq (Exec.lit ..)
  apply Exec.seq (Exec.op ..)
  rw [← foldHead_out] at hw
  exact Exec.seq hw (Exec.mov ..)

theorem foldCode_ok {d : ℕ} {base : Cfg} {count init step : Code}
    {a b : Trace ℕ} {f : ℕ → ℕ → Trace ℕ}
    (ha : ∃ u, Exec count base u ∧ Sim d base a u)
    (hb : ∀ s, s.mem=base.mem → (∀ j < d, s.regs j=base.regs j) → s.regs d=a.out →
      ∃ v, Exec init s v ∧ Sim (d+1) s b v)
    (hs : ∀ i, i<a.out → ∀ s, FoldAt d base s a.out i (loop f b.out i).out →
      ∃ u, Exec step s u ∧ Sim (d+3) s (f i (loop f b.out i).out) u)
    (ha' : a.out≤a.peak) (hb' : b.out≤b.peak)
    (hf : ∀ i x, (f i x).out≤(f i x).peak) :
    ∃ u, Exec (foldCode d count init step) base u ∧
      Sim d base (a.bind fun k => b.bind fun z => loop f z k) u := by
  obtain ⟨u,hu,hsu⟩ := ha
  obtain ⟨v,hv,hsv⟩ := hb _ hsu.mem hsu.keep hsu.value
  have hm : v.out.mem=base.mem := hsv.mem.trans hsu.mem
  have hk : ∀ j < d, v.out.regs j=base.regs j :=
    fun j hj => (hsv.keep j (by omega)).trans (hsu.keep j hj)
  have hc : v.out.regs d=a.out := (hsv.keep d (by omega)).trans hsu.value
  have hz : v.out.regs (d+1)=b.out := hsv.value
  let M := max a.peak (max b.peak (loop f b.out a.out).peak)
  have hM₁ : a.peak≤M := le_max_left ..
  have hM₂ : b.peak≤M := (le_max_left ..).trans (le_max_right ..)
  have hM₃ : (loop f b.out a.out).peak≤M := (le_max_right ..).trans (le_max_right ..)
  have hcM : a.out≤M := ha'.trans hM₁
  have hzM : b.out≤M := hb'.trans hM₂
  have hhead : FoldAt d base (foldHead d v.out) a.out 0 b.out :=
    foldHead_at hm hk hc hz
  obtain ⟨w,hw,hwf,hwt,hwp,hwv⟩ :=
    foldLoop_ok hf hcM hM₃ hs a.out 0 (foldHead d v.out) (by omega) hhead
  have hwv' : w.valid = (loop f b.out a.out).valid := by
    simpa only [loop,Trace.pay,Bool.true_and] using hwv
  have hwm : w.out.mem=base.mem := hwf.mem
  have hwk : ∀ j < d, w.out.regs j=base.regs j := hwf.keep
  have hwz : w.out.regs (d+1)=(loop f b.out a.out).out := hwf.accum
  have hwzM : w.out.regs (d+1)≤M := hwz.le.trans (foldPrefix_out f b.out hf hzM hM₃ (le_refl _))
  refine ⟨foldCodeTrace d u v w, foldCode_exec hu hv hw, ?_⟩
  constructor
  · simpa [foldCodeTrace,Trace.bind,Trace.pay,Cfg.set] using hwm
  · intro j hj
    have hj' : j ≠ d := by omega
    simpa [foldCodeTrace,Trace.bind,Trace.pay,Cfg.set,write,hj'] using hwk j hj
  · simpa [foldCodeTrace,Trace.bind,Trace.pay,Cfg.set,write] using hwz
  · simp only [foldCodeTrace,Trace.bind,Trace.pay,opTrace,Op.time,Op.run]
    have h₁ := hsu.ticks
    have h₂ := hsv.ticks
    simp only [loop,Trace.pay] at hwt
    omega
  · change (foldCodeTrace d u v w).peak ≤ M
    simp only [foldCodeTrace,Trace.bind,Trace.pay]
    refine max_le (hsu.peak.trans hM₁) (max_le (hsv.peak.trans hM₂) ?_)
    refine max_le (Nat.zero_le _) (max_le ?_ (max_le hwp hwzM))
    exact foldHead_peak (hc.trans_le hcM)
  · simp only [foldCodeTrace,Trace.bind,Trace.pay,opTrace,Op.legal,Op.run,
      Bool.true_and,Bool.and_true]
    rw [hsu.valid,hsv.valid,hwv']

end BSV2.RAM.Lower

