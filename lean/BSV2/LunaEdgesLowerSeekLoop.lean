import BSV2.LunaEdgesLowerSeekBody

namespace BSV2.RAM.Lower
open Trace

structure SeekResult (d : ℕ) (base : Cfg) (k M : ℕ) (v : Trace ℕ) (u : Trace Cfg) : Prop where
  frame : SeekFrame d base u.out k v.out 0
  ticks : u.ticks ≤ 10*v.ticks
  peak : u.peak ≤ M
  valid : u.valid = v.valid

theorem seekLoop_ok {d k M : ℕ} {base : Cfg} {test : Code} {f : ℕ → Trace ℕ}
    (ht : ∀ i<k, ∀ s, SeekFrame d base s k i 1 →
      ∃ u, Exec test s u ∧ Sim (d+2) s (f i) u)
    (ho : ∀ i, (f i).out ≤ (f i).peak) (hk : k ≤ M)
    (n i : ℕ) (s : Cfg) (he : i+n=k)
    (hs : SeekFrame d base s k i (if i<k then 1 else 0))
    (hp : (Trace.seek f i n).peak ≤ M) :
    ∃ u, Exec (.loop (d+2) (seekBody d test)) s u ∧
      SeekResult d base k M (Trace.seek f i n) u := by
  induction n generalizing i s with
  | zero =>
    have hi : i=k := by omega
    have hf : s.regs (d+2)=0 := by simpa only [hi,lt_self_iff_false,ite_false] using hs.flag
    refine ⟨_,Exec.done hf,?_⟩
    constructor
    · change SeekFrame d base s k i 0
      exact ⟨hs.mem,hs.keep,hs.count,hs.index,hf⟩
    · change 1 ≤ 10*1
      decide
    · change s.regs (d+2) ≤ M
      rw [hf]
      exact Nat.zero_le _
    · rfl
  | succ n ih =>
    have hi : i<k := by omega
    have hf : s.regs (d+2)=1 := by simpa only [hi,ite_true] using hs.flag
    have hf' : s.regs (d+2) ≠ 0 := by rw [hf]; decide
    have hs' : SeekFrame d base s k i 1 := ⟨hs.mem,hs.keep,hs.count,hs.index,hf⟩
    obtain ⟨v,hv,hvs⟩ := ht i hi s hs'
    by_cases hz : (f i).out=0
    · have hp' : (f i).peak ≤ M := by
        simp only [Trace.seek,Trace.bind,Trace.pay,hz,ite_true] at hp
        omega
      obtain ⟨hb,hbt,hbp,hbv⟩ := seekBody_ok hs' hi hk (ho i) hp' hvs
      have hbf : SeekFrame d base (seekBodyTrace d v).out k i 0 := by
        simpa only [hz,ite_true] using hb
      refine ⟨_,Exec.step hf' (seekBody_exec hv) (Exec.done hbf.flag),?_⟩
      constructor
      · change SeekFrame d base (seekBodyTrace d v).out k (Trace.seek f i (n+1)).out 0
        simpa only [Trace.seek,Trace.bind,Trace.pay,hz,ite_true] using hbf
      · simp only [pre,Trace.bind,Trace.pay,Trace.seek,hz,ite_true]
        omega
      · simp only [pre,Trace.bind,Trace.pay,hf,hbf.flag]
        have hm : 1 ≤ M := by omega
        omega
      · simp only [pre,Trace.bind,Trace.pay,Trace.seek,hz,ite_true,Bool.and_true]
        exact hbv
    · have hp' : (f i).peak ≤ M := by
        simp only [Trace.seek,Trace.bind,Trace.pay,hz,ite_false] at hp
        omega
      have hp'' : (Trace.seek f (i+1) n).peak ≤ M := by
        simp only [Trace.seek,Trace.bind,Trace.pay,hz,ite_false] at hp
        omega
      obtain ⟨hb,hbt,hbp,hbv⟩ := seekBody_ok hs' hi hk (ho i) hp' hvs
      have hbf : SeekFrame d base (seekBodyTrace d v).out k (i+1)
          (if i+1<k then 1 else 0) := by
        simpa only [hz,ite_false] using hb
      obtain ⟨w,hw,hws⟩ := ih (i+1) (seekBodyTrace d v).out (by omega) hbf hp''
      refine ⟨_,Exec.step hf' (seekBody_exec hv) hw,?_⟩
      constructor
      · change SeekFrame d base w.out k (Trace.seek f i (n+1)).out 0
        simpa only [Trace.seek,Trace.bind,Trace.pay,hz,ite_false] using hws.frame
      · simp only [pre,Trace.bind,Trace.pay,Trace.seek,hz,ite_false]
        have := hws.ticks
        omega
      · simp only [pre,Trace.bind,hf]
        have := hws.peak
        have hm : 1 ≤ M := by omega
        omega
      · simp only [pre,Trace.bind,Trace.pay,Trace.seek,hz,ite_false,Bool.true_and]
        rw [hbv,hws.valid]
         
end BSV2.RAM.Lower

