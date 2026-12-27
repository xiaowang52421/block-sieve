import BSV2.MeterImpulse
import BSV2.MeterExponent
import BSV2.LunaEdgesMachineWrite

/-! Any solution in this layout must write at least one output word per quotient on a single legal input. This applies to the measured primitive cost as well as instruction count. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

theorem AnswerCost.output_lower (h : AnswerCost b K R P n xs) (hb : 2 ≤ b) :
    (quotients n).card ≤ work b K R P n xs := by
  obtain ⟨u,v,a,c,hc,hs,ho⟩ := h.impulse
  obtain ⟨he,ha,_⟩ := hs.stops
  obtain ⟨A,hA,hw⟩ := he.write_bound
  exact (output_changed hb ho A hw).trans (hA.trans (ha.trans hc))

theorem RunsProblem.output_lower (h : RunsProblem b K R P) (hb : 2 ≤ b) (n : ℕ) :
    (quotients n).card ≤ totalWork b K R P n :=
  (h.2 n).1.output_lower hb

theorem RunsProblem.sqrt_lower (h : RunsProblem b K R P) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    Real.sqrt n ≤ (totalWork b K R P n:ℝ) :=
  (sqrt_le_card hn).trans (Nat.cast_le.mpr (h.output_lower hb n))

theorem RunsProblem.floor_lower (h : RunsProblem b K R P) (hb : 2 ≤ b) (n : ℕ) :
    n.sqrt ≤ totalWork b K R P n :=
  (quotient_card_ge n).trans (h.output_lower hb n)

end BSV2.RAM.Machine
