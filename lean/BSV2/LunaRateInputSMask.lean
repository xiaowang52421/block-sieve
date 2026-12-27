import BSV2.RAMLongMaskTime

namespace BSV2.RAM.Main.Job

open Finset Cost Supply

/-- Mask visitation is bounded for every valid layout, independently of the
resolution used to obtain it. -/
theorem masks_input_bound {p n L S : ℕ} [Fact p.Prime]
    (h : Seed.Ready p n L S) (hn : 0 < n) :
    (∑ j ∈ range (H n+3), (Seed.period n p L S+1+prefixLength n j+1)) ≤
      44*n.sqrt := by
  have e (j : ℕ) : Seed.period n p L S+1+prefixLength n j+1 =
      h.layout.N+2+prefixLength n j := by
    change h.layout.N+1+prefixLength n j+1 = _
    omega
  calc
    _ = (H n+3)*(h.layout.N+2) + (∑ j ∈ range (H n+3), prefixLength n j) := by
      simp only [e, sum_add_distrib, sum_const, card_range, smul_eq_mul]
      ring
    _ ≤ 12*n.sqrt + 32*n.sqrt := Nat.add_le_add (level_counts h) (prefix_sum hn)
    _ = _ := by ring

end BSV2.RAM.Main.Job
