import BSV2.UnitStepExact

/-! The main, classical and single-program estimates for the attained maximum number of actual unit transitions of the finite machine. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

open Asymptotics Filter Real Cost

theorem classical (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr), Solves b K R P ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (worstTime b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,ht⟩ := Machine.classical_time hb
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,k,P,hs,?_⟩
  rw [he]
  exact ht

theorem uniform (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (j : ℕ → ℕ), Solves b K R P ∧
      Tendsto j atTop atTop ∧ (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      Budgeted (fun n => 2*j n) k (worstTime b K R P) ∧
      Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (worstTime b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (worstTime b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,k,P,j,h,ht⟩ := Machine.uniform_time hb
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,k,P,j,hs,?_⟩
  rw [he]
  exact ht

theorem main (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), Solves b K R P ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (worstTime b K R P n:ℝ)) =O[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,P,h,ht⟩ := Machine.main_time hb
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,P,hs,?_⟩
  rw [he]
  exact ht

theorem literal (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), Solves b K R P ∧
      (∀ n, (quotients n).card ≤ worstTime b K R P n) ∧
      VanishingPower (worstTime b K R P) (fun n => Real.sqrt n) (fun n => logb 2 n) ∧
      VanishingPower (worstTime b K R P) (fun n => (n.sqrt:ℝ)) (fun n => (H n:ℝ)) := by
  obtain ⟨K,R,P,h,ht⟩ := Machine.literal_uniform_time hb
  obtain ⟨hs,he⟩ := solved h
  refine ⟨K,R,P,hs,?_⟩
  rw [he]
  exact ht

end BSV2.RAM.Machine.UnitStep
