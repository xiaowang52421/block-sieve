import BSV2.LunaSectionPolyRead

/-! The dimensions and cost of the reconstructed plan agree with the header. -/
namespace BSV2.Appendix.Product.Tape.Plan
variable {b : ℕ} {P : Plan (ZMod b)} {m : ℕ → ℕ}
  (hm : ∀ i < P.length, m i = P.datum i)

include hm

theorem reconstructed_width : (reconstructedPlan (b:=b) m).width = P.width := read_width hm

theorem reconstructed_depth : (reconstructedPlan (b:=b) m).depth = P.depth := read_depth hm

theorem reconstructed_length : (reconstructedPlan (b:=b) m).length = P.length := by
  simp only [length, layerWords, reconstructed_width hm, reconstructed_depth hm]

theorem reconstructed_cost : (reconstructedPlan (b:=b) m).cost = P.cost := by
  simp only [cost, reconstructed_width hm, reconstructed_depth hm]

end BSV2.Appendix.Product.Tape.Plan