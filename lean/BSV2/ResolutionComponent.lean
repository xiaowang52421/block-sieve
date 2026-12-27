import BSV2.ResolutionContracts
import BSV2.RAMCRTSemantics

/-! Each prime-power component receives the very same resolution as the correction and must preserve the preceding columns. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main Main.Job
open Recovery (block)
open Appendix.Gen.Emit

def Component (i : Part b) (k : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Smooth n (parameter n) → Resolution n S →
    ∀ B, (n+2)^(50+k) ≤ B → ∀ z : Recovery.Space n b S B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Recovery.Finished m z.labels F G →
        ∃ w, Cmd.Runs m (context s 0 n S) B (T n S) w c ∧ Region n 8 m w ∧
          Prefix.Input w n (block n 10) (CRT.value i z.labels F G)

def HasComponent (α : ℝ) (i : Part b) :=
  ∃ (k j : ℕ) (T : ℕ → ℕ → ℕ) (c : Cmd), Budget α j T ∧ Component i k T c

end BSV2.RAM.AtResolution
