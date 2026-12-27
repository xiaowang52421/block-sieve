import BSV2.LunaEdgesDirectoryProgram
import BSV2.LunaSelectDirectoryDump
import BSV2.LunaSectionDirectoryStart
import BSV2.RAMTape

/-! Run a zero-origin program in arbitrary memory and export just its output interval. -/
namespace BSV2.RAM.Directory
open Trace

def simulate (q : Cmd) : Cmd :=
  .seq (start 1) (.seq (compile 1 q) (dump 1))

theorem simulate_ok {B w dst L T P G k : ℕ} {r v : Mem} {q : Cmd}
    (R : Room B w (dst+L) T P) (H : Env 1 w (dst+L) (push 0 k) r)
    (hd : r 3 = dst) (hl : r 4 = L) (hL : L ≤ B)
    (hg : block w (dst+L) (T+1) ≤ dst+G)
    (hq : Cmd.Runs 0 (push 0 k) B T v q) (z : Mem) :
    ∃ m, Cmd.Runs z r P ((T+2*L+3)*fee w) m (simulate q) ∧
      (∀ i<L, m (dst+i)=v i) ∧ Keeps dst G z m := by
  obtain ⟨m₀,h₀,s₀⟩ := start_ok R H.toHeader z
  obtain ⟨n,m₁,hn,h₁,s₁⟩ := compile_ok R H s₀ (Nat.zero_add T).le hq
  rw [Nat.zero_add] at hn
  obtain ⟨m,h₂,ho,he⟩ := dump_ok R H.toHeader s₁ hn hd hl rfl hL
  refine ⟨m,(Cmd.seq_ok h₀ (Cmd.seq_ok h₁ h₂)).mono ?_,ho,?_⟩
  · exact le_of_eq (by ring)
  · intro a ha
    have hf : block w (dst+L) (n+1) ≤ dst+G :=
      (block_mono w (dst+L) (Nat.succ_le_succ hn)).trans hg
    have := base_lt_block w (dst+L) (n+1)
    exact (he a (by omega)).trans (s₁.keeps a (by omega))

end BSV2.RAM.Directory
