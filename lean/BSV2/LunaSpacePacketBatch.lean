import BSV2.LunaSpacePacketWords
import BSV2.BundleRoots

/-! Encode a whole batch of arbitrary packet rows at the selected front. -/
namespace BSV2.Bundle
open Radix

theorem vector_batch (l : Large n b) (o : Ordinary n v) (Y : ℕ → ℕ → ZMod b) :
    ∃ x : ℕ → ℕ, ∀ k < rootCount n v,
      Clean (base n) b (slots n) (x k) ∧ x k < limit n ∧
        ∀ d ∈ (front n v).divisors, readBack b n (front n v) d (x k) = Y k d := by
  refine ⟨fun k => vectorWord n (front n v) (Y k),fun k _ => ?_⟩
  have h := vectorWord_ok l o (front_cut n o.pos) (front_fit l v) (Y k)
  exact ⟨h.1,h.1.1,h.2⟩

end BSV2.Bundle

