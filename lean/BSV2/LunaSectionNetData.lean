import BSV2.PolyFixedRead

/-! Recover the dimensions and cost from a recorded plan. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM

variable {b l u t : ℕ} {z : ZMod b} {m : Mem} {v : Fin u → ZMod b}

theorem Recorded.net_table (h : Recorded l z m t u v) :
    ∀ i < (circuit l z u).length, m (t+i) = (circuit l z u).datum i := by
  have he : (circuit l z u).length = page u := by
    simp only [Plan.length, Plan.layerWords, circuit, page]
  exact fun i hi => h.1 i (he ▸ hi)

theorem Recorded.net_width (h : Recorded l z m t u v) :
    2*u ≤ (reconstructedPlan (b:=b) (fun i => m (t+i))).width := by
  rw [Plan.reconstructed_width h.net_table]
  change 2*u ≤ width u
  by_cases hu : u=0
  · subst u
    exact Nat.zero_le _
  · exact input_le (Nat.pos_of_ne_zero hu)

theorem Recorded.net_cost (h : Recorded l z m t u v) :
    (reconstructedPlan (b:=b) (fun i => m (t+i))).cost ≤ gateLimit u := by
  rw [Plan.reconstructed_cost h.net_table]
  exact circuit_cost l z u

end BSV2.Appendix.Product.Tape.Fixed