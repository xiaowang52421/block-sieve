import BSV2.ResolutionMachine
import BSV2.UnitStepTradeoff

/-! Variable resolution and rational balancing for the exact number of unit transitions of fixed finite-word machines. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main Machine
open UnitStep

theorem variable_units (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : Tradeoff b α :=
  tradeoff (linked_of_listings hb hu hl hh) hb

theorem strict_units (hb : 2 ≤ b) (ha : 1/2 < α) : Tradeoff b α :=
  tradeoff (linked_strict hb ha) hb

theorem rational_units (hb : 2 ≤ b) (u : ℚ) (hu : GeneratedKernels b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hh : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), Profile b (u:ℝ) k q ∧ 0 < d ∧
      4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧ Selection b a d k q :=
  (variable_units hb hu hl hh).rational hl hh

theorem variable_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R C k : ℕ) (P : List Instr), SolvesAtResolution b K R P ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
        (time b K R P n [n,S]:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
          ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k) := by
  obtain ⟨q,k,⟨K,R,C,hp,ht⟩,_⟩ := variable_units hb hu hl hh
  exact ⟨K,R,C,k,_,hp,ht⟩

end BSV2.RAM.AtResolution
