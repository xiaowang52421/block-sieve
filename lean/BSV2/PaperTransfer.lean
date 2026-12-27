import BSV2.PaperBounds
import BSV2.ResolutionUnit

/-! The conditional transfer and balance on arbitrary arrays. The effective listing hypothesis is retained even at the left endpoint. Every bound uses the maximum number of single transitions on all legal completions. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Main

def Exponent (b : ℕ) (β : ℝ) : Prop :=
  ∃ (K R k : ℕ) (P : List Instr), Fixed K R P ∧
    (∀ n, TableSolvesAt b K R P n [n]) ∧
    (fun n => (T b K R P n:ℝ)) =O[atTop]
      (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^β*(ell n:ℝ)^k) ∧
    (fun n => (T b K R P n:ℝ)) =O[atTop]
      (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^β *
        (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k)

theorem transfer (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : Exponent b (α-1/2) := by
  obtain ⟨K,R,k,P,h,ht⟩ := UnitStep.transfer hb hu hl hh
  refine ⟨K,R,k,P,h.1,h.tables.2,?_⟩
  rw [time_eq]
  exact ht

theorem balance (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : Exponent b ((α-1/2)/2) := by
  obtain ⟨K,R,k,P,h,ht⟩ := UnitStep.balance hb hu hl hh
  refine ⟨K,R,k,P,h.1,h.tables.2,?_⟩
  rw [time_eq]
  exact ht

end BSV2.Paper
