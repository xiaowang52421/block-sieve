import BSV2.LunaSpaceInputSLoop

/-! The three layer contracts and their common input-sensitive budget. -/
namespace BSV2.RAM.AtResolution

def LongProgram (p d b : ℕ) [Fact p.Prime] (α : ℝ) :=
  ∃ (N k : ℕ) (T : ℕ → ℕ → ℕ → ℕ), Budget α k (layerTime T) ∧
    Layers p d b N T false 11 ∧ Layers p d b N T false 12 ∧ Layers p d b N T true 11

end BSV2.RAM.AtResolution
