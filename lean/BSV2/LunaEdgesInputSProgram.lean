import BSV2.LunaEdgesInputSGuard
import BSV2.LunaRateInputSBudgetOverhead

/-! Combine a uniform main program with the input-sensitive overhead. -/
namespace BSV2.RAM.AtResolution
open Filter
variable {b d k : ℕ} {α : ℝ} {T : ℕ → ℕ → ℕ} {p : Cmd}

theorem program_of_main [NeZero b] (hb : 2 ≤ b) (hp : Implements b d T p)
    (ht : Budget α k T) :
    ∃ (c : ℕ) (T' : ℕ → ℕ → ℕ) (q : Cmd), Solves b c T' q ∧ Budget α (max 9 k) T' := by
  obtain ⟨N,hN⟩ := (assemble_ok hb hp).complete
  refine ⟨_,_,_,hN,((overhead_budget α).add ht).mono ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro S _
  rw [guardTime, ite_eq_right (not_lt.mpr hn)]
  unfold total
  omega

end BSV2.RAM.AtResolution
