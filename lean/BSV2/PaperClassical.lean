import BSV2.PaperAssemble

/-! The classical quarter exponent. The stage expression is the literal four in the compiled program. Neither input size nor an accuracy parameter is used to choose that program. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

theorem classical_algorithm (hb : 2 ≤ b) :
    ∃ (N c k : ℕ) (p : Cmd),
      let P := Machine.compile (guarded N b (Recovery.assemble (.lit 4) b p))
      let K := Machine.width b c P
      let R := Machine.slots P+1
      Solves b K R P ∧ (∀ n, (quotients n).card ≤ worstTime b K R P n) ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨N,c,k,p,hs,hl,ht⟩ := assemble hb quarter_den Main.staged_classical
  exact ⟨N,c,k,p,hs,hl,ht.quarter,ht.quarter.trans (literal_classical k)⟩

end BSV2.Paper
