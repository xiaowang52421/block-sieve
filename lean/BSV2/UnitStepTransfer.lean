import BSV2.UnitStepMain
import BSV2.MeterLinked

/-! Both conditional rates apply for every admissible exponent, including the endpoint when the listing algorithm is supplied. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

open Asymptotics Filter Real Cost Main
variable {α : ℝ}

theorem transfer (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), Solves b K R P ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target (α-1/2) n*(ell n:ℝ)^k) ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(α-1/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,ht⟩ := MeterRate.transfer_bound hb hu hl hh
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,k,P,hs,?_⟩
  rw [he]
  exact ht

theorem balance (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), Solves b K R P ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target ((α-1/2)/2) n*(ell n:ℝ)^k) ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^((α-1/2)/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,ht⟩ := MeterRate.balance_bound hb hu hl hh
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,k,P,hs,?_⟩
  rw [he]
  exact ht

end BSV2.RAM.Machine.UnitStep
