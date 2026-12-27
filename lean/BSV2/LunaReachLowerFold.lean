import BSV2.LunaReachLowerFoldLoop

/-! The target loop runs forwards, while the source trace records prefixes. -/
namespace BSV2.RAM.Lower
open Trace
variable {f : ℕ → ℕ → Trace ℕ} {z i k : ℕ}

theorem foldPrefix_ticks (f : ℕ → ℕ → Trace ℕ) (z i : ℕ) :
    (loop f z (i+1)).ticks = (loop f z i).ticks + (f i (loop f z i).out).ticks + 3 := by
  simp only [loop,Trace.bind,Trace.pay]
  omega

theorem foldPrefix_valid (f : ℕ → ℕ → Trace ℕ) (z i : ℕ) :
    (loop f z (i+1)).valid = ((loop f z i).valid && (f i (loop f z i).out).valid) := by
  simp only [loop,Trace.bind,Trace.pay,Bool.and_true]

theorem foldPrefix_peak (f : ℕ → ℕ → Trace ℕ) (z : ℕ) (h : i≤k) :
    (loop f z i).peak ≤ (loop f z k).peak := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (le_max_left _ _)

theorem foldPrefix_step_peak (f : ℕ → ℕ → Trace ℕ) (z : ℕ) (h : i<k) :
    (f i (loop f z i).out).peak ≤ (loop f z k).peak :=
  ((le_max_left _ _).trans (le_max_right (loop f z i).peak _)).trans
    (foldPrefix_peak f z (show i+1≤k by omega))

theorem foldPrefix_out (f : ℕ → ℕ → Trace ℕ) (z : ℕ)
    (ho : ∀ i a, (f i a).out ≤ (f i a).peak) (hz : z≤M)
    (hk : (loop f z k).peak≤M) (hi : i≤k) : (loop f z i).out≤M := by
  cases i with
  | zero => exact hz
  | succ i =>
    exact (ho _ _).trans ((foldPrefix_step_peak f z (show i<k by omega)).trans hk)

/-- Simulate the remaining iterations starting after a source prefix. The
    validity of that prefix is combined with the target suffix validity. -/
theorem foldLoop_ok {d k M z : ℕ} {base : Cfg} {step : Code} {f : ℕ → ℕ → Trace ℕ}
    (ho : ∀ i a, (f i a).out ≤ (f i a).peak)
    (hk : k≤M) (hp : (loop f z k).peak≤M)
    (hs : ∀ i, i<k → ∀ s, FoldAt d base s k i (loop f z i).out →
      ∃ u, Exec step s u ∧ Sim (d+3) s (f i (loop f z i).out) u)
    (n i : ℕ) (s : Cfg) (he : i+n=k) (hf : FoldAt d base s k i (loop f z i).out) :
    ∃ u, Exec (.loop (d+3) (foldBody d step)) s u ∧
      FoldAt d base u.out k k (loop f z k).out ∧
      u.ticks + 10*(loop f z i).ticks ≤ 10*(loop f z k).ticks+1 ∧
      u.peak≤M ∧ ((loop f z i).valid && u.valid) = (loop f z k).valid := by
  induction n generalizing i s with
  | zero =>
    have hi : i=k := by omega
    subst i
    have ht : s.regs (d+3)=0 := by simpa using hf.flag
    refine ⟨_, Exec.done ht, hf, ?_, ?_, ?_⟩
    · simp only [Trace.pay]
      omega
    · simp only [Trace.pay,ht]
      exact Nat.zero_le _
    · simp only [Trace.pay,Bool.and_true]
  | succ n ih =>
    have hi : i<k := by omega
    obtain ⟨v,hv,hvs⟩ := hs i hi s hf
    have hbp := (foldPrefix_step_peak f z hi).trans hp
    have hbo := (ho _ _).trans hbp
    obtain ⟨hframe,ht,hpeak,hvalid⟩ := foldBody_ok hf hi hk hbo hbp hvs
    obtain ⟨u,hu,huf,hut,hup,huv⟩ :=
      ih (i+1) (foldBodyTrace d v).out (by omega) (by
        change FoldAt d base (foldBodyTrace d v).out k (i+1)
          (f i (loop f z i).out).out
        exact hframe)
    have hflag : s.regs (d+3) ≠ 0 := by simp [hf.flag,hi]
    refine ⟨_, Exec.step hflag (foldBody_exec hv) hu, huf, ?_, ?_, ?_⟩
    · simp only [pre,Trace.bind]
      have heq := foldPrefix_ticks f z i
      omega
    · simp only [pre,Trace.bind]
      have hflag1 : s.regs (d+3) = 1 := by simp [hf.flag,hi]
      rw [hflag1]
      exact max_le (by omega) (max_le hpeak (max_le (Nat.zero_le _) hup))
    · simp only [pre,Trace.bind,hvalid,← Bool.and_assoc]
      rw [← foldPrefix_valid]
      exact huv

end BSV2.RAM.Lower


