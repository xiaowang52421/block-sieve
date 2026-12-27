import BSV2.LunaEdgesLowerBasic
import BSV2.LunaSelectLowerTrace

/-! Counted execution of a compiled body by a primitive countdown loop. -/
namespace BSV2.RAM.Lower

open Trace

def forward {A : Type} (f : ℕ → A → Trace A) (i : ℕ) : ℕ → A → Trace A
  | 0, a => pay a 0 0
  | k+1, a => (f i a).bind fun b => (pay b 3 (i+1)).bind fun c => forward f (i+1) k c

theorem bind_assoc {A B C : Type} (x : Trace A) (f : A → Trace B) (g : B → Trace C) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  cases x with
  | mk a t p v =>
    cases hf : f a with
    | mk b u q w =>
      cases hg : g b with
      | mk c s r z =>
        simp [Trace.bind, hf, hg, Nat.add_assoc, max_assoc, Bool.and_assoc]

theorem loop_forward {A : Type} (f : ℕ → A → Trace A) (z : A) (i k : ℕ) :
    (Trace.loop f z i).bind (forward f i k) = Trace.loop f z (i+k) := by
  induction k generalizing i with
  | zero =>
    simp only [forward, Nat.add_zero]
    cases Trace.loop f z i
    simp [Trace.bind, Trace.pay]
  | succ k ih =>
    rw [show i + (k+1) = (i+1)+k by omega, ← ih (i+1)]
    simp only [Trace.loop, forward]
    rw [bind_assoc]
    apply congrArg
    funext a
    rw [bind_assoc]

theorem loop_forward_zero {A : Type} (f : ℕ → A → Trace A) (z : A) (k : ℕ) :
    Trace.loop f z k = (pay z 2 0).bind (forward f 0 k) := by
  simpa only [Trace.loop, Nat.zero_add] using (loop_forward f z 0 k).symm

theorem forward_length {A : Type} (f : ℕ → A → Trace A) (i k : ℕ) (a : A) :
    i+k ≤ max i (forward f i k a).peak := by
  induction k generalizing i a with
  | zero => simp
  | succ k ih =>
    have h := ih (i+1) (f i a).out
    simp only [forward, Trace.bind, Trace.pay] at *
    omega

def advanceCode (d : ℕ) : Code :=
  .seq (.lit (d+2) 1) <| .seq (.op (d+1) .add (d+1) (d+2)) (.op d .sub d (d+2))

def advanceTrace (d : ℕ) (s : Cfg) : Trace Cfg :=
  let a := s.set (d+2) 1
  let b := a.set (d+1) (Op.add.run (a.regs (d+1)) (a.regs (d+2)))
  let c := b.set d (Op.sub.run (b.regs d) (b.regs (d+2)))
  (pay a 1 1).bind fun _ =>
    (⟨b,Op.add.time,max (a.regs (d+1)) (max (a.regs (d+2))
      (Op.add.run (a.regs (d+1)) (a.regs (d+2)))),true⟩ : Trace Cfg).bind fun _ =>
      ⟨c,Op.sub.time,max (b.regs d) (max (b.regs (d+2))
        (Op.sub.run (b.regs d) (b.regs (d+2)))),true⟩

theorem advance_exec (d : ℕ) (s : Cfg) : Exec (advanceCode d) s (advanceTrace d s) := by
  exact Exec.seq (Exec.lit ..) (Exec.seq (Exec.op ..) (Exec.op ..))

theorem advance_spec (d n i : ℕ) (s : Cfg)
    (hn : s.regs d = n+1) (hi : s.regs (d+1) = i) :
    let t := advanceTrace d s
    t.out.mem = s.mem ∧ t.out.regs d = n ∧ t.out.regs (d+1) = i+1 ∧
      (∀ j < d, t.out.regs j = s.regs j) ∧
      t.ticks = 4 ∧ t.peak ≤ max 1 (max (n+1) (i+1)) ∧ t.valid = true := by
  dsimp only
  simp (disch := omega) [advanceTrace, Trace.bind, Trace.pay, Cfg.set, write, Op.run, Op.time, hn, hi]
  constructor
  · intro j hj
    simp (disch := omega) [show j ≠ d by omega, show j ≠ d+1 by omega,
      show j ≠ d+2 by omega]
  · omega

end BSV2.RAM.Lower



namespace BSV2.RAM.Lower

open Trace

def BodyRunAt (d c : ℕ) (body : Code) (f : ℕ → Mem → Trace Mem) (base : Mem) : Prop :=
  ∀ (s : Cfg) (i : ℕ), (∀ j < d, s.regs j = base j) → s.regs (d+1) = i →
    ∃ t, Exec body s t ∧ t.out.mem = (f i s.mem).out ∧
      (∀ j < d+2, t.out.regs j = s.regs j) ∧
      t.ticks ≤ c*(f i s.mem).ticks ∧
      t.peak ≤ max 1 (f i s.mem).peak ∧ t.valid = (f i s.mem).valid

theorem count_exec_at {d c : ℕ} {body : Code} {f : ℕ → Mem → Trace Mem} {base : Mem}
    (hc : 2 ≤ c) (hb : BodyRunAt d c body f base) (n i : ℕ) (s : Cfg)
    (hn : s.regs d = n) (hi : s.regs (d+1) = i)
    (hs : ∀ j < d, s.regs j = base j) :
    ∃ t, Exec (.loop d (.seq body (advanceCode d))) s t ∧
      t.out.mem = (forward f i n s.mem).out ∧
      (∀ j < d, t.out.regs j = s.regs j) ∧
      t.ticks ≤ c*(forward f i n s.mem).ticks+1 ∧
      t.peak ≤ max 1 (forward f i n s.mem).peak ∧
      t.valid = (forward f i n s.mem).valid := by
  induction n generalizing i s with
  | zero =>
    refine ⟨_, Exec.done hn, ?_⟩
    simp [forward, Trace.pay, hn]
  | succ n ih =>
    obtain ⟨u,hu,hm,hr,ht,hp,hv⟩ := hb s i hs hi
    have hn' : u.out.regs d = n+1 := (hr d (by omega)).trans hn
    have hi' : u.out.regs (d+1) = i := (hr (d+1) (by omega)).trans hi
    obtain ⟨ha,hnd,hia,hra,hta,hpa,hva⟩ := advance_spec d n i u.out hn' hi'
    let v := u.bind fun _ => advanceTrace d u.out
    have he : Exec (.seq body (advanceCode d)) s v :=
      Exec.seq hu (advance_exec d u.out)
    have hm' : v.out.mem = (f i s.mem).out := ha.trans hm
    have hn'' : v.out.regs d = n := hnd
    have hi'' : v.out.regs (d+1) = i+1 := hia
    have hr' (j : ℕ) (hj : j < d) : v.out.regs j = s.regs j :=
      (hra j hj).trans (hr j (by omega))
    obtain ⟨w,hw,hwm,hwr,hwt,hwp,hwv⟩ := ih (i+1) v.out hn'' hi'' (fun j hj => (hr' j hj).trans (hs j hj))
    refine ⟨_, Exec.step (by rw [hn]; omega) he hw, ?_⟩
    have hlen : i+(n+1) ≤ (forward f i (n+1) s.mem).peak := by
      have h := forward_length f i (n+1) s.mem
      omega
    have hm'' : (forward f (i+1) n v.out.mem) = (forward f (i+1) n (f i s.mem).out) := by
      rw [hm']
    simp only [pre, Trace.bind] 
    constructor
    · simpa only [forward, Trace.bind, Trace.pay] using hwm.trans (congrArg Trace.out hm'')
    constructor
    · intro j hj
      exact (hwr j hj).trans (hr' j hj)
    constructor
    · simp only [forward, Trace.bind, Trace.pay, v, hta] at *
      rw [hm''] at hwt
      rw [Nat.mul_add, Nat.mul_add]
      omega
    constructor
    · simp only [forward, Trace.bind, Trace.pay] at hlen ⊢
      simp only [v, Trace.bind, hta] at *
      rw [hm''] at hwp
      omega
    · simp only [forward, Trace.bind, Trace.pay, Bool.true_and] 
      rw [hm''] at hwv
      simp only [v, Trace.bind, hva, Bool.and_true, hv]
      exact congrArg (fun b => (f i s.mem).valid && b) hwv

end BSV2.RAM.Lower




