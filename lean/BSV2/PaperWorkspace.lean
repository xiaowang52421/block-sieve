import BSV2.PaperSupply
import BSV2.LunaRateWorkspaceDesign

/-! Every remaining candidate prime has a phase in the constructed ring. Any such phase admits the promised depth with arbitrary auxiliary entries restored, including candidates that are not selected for an axis. -/
namespace BSV2.Paper
open RAM Supply Cost Filter
variable {b p n L q S d : ℕ}

open Sync

theorem workspace [Fact p.Prime] (h : Seed.Ready p n L S) (d : ℕ)
    (hq : q ∈ usable p L) :
    let E := AdjoinRoot (h.design d).poly
    Nonempty (Phase E q) ∧
    ((2*(2409*(1+Nat.clog 2 q)):ℕ):ℝ) ≤ 4818*(2+Real.logb 2 (q:ℝ)) ∧
    ∀ F : Phase E q, LayerSpace (2*(2409*(1+Nat.clog 2 q))) (16*q)
      F.forwardMatrix.mulVec := by
  have h₁ := good hq
  have h₂ : q ∣ goodPrimes p L := Finset.dvd_prod_of_mem (fun q => q) hq
  refine ⟨(h.design d).roots _ h₁.1.pos (dvd_mul_of_dvd_right h₂ _),
    workspace_depth_log h₁.1.two_le,fun F => ?_⟩
  exact workspace_prime_layers F (h.local_ring d) h₁.1 (radix_choice p)
    (fun _ => Workspace.padPhase (h.design d) h₁.2.2.1)

end BSV2.Paper
