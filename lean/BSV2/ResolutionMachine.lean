import BSV2.ResolutionExecute
import BSV2.MachineBalanced

/-! The externally supplied and the internally balanced parameter use the very same convolution body. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

open Main Machine

theorem linked_of_stages (hb : 2 ≤ b) (h : ∀ i : Part b, Staged α i) : Linked b α := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,k,T,q,hT,hq⟩ := main_of_stages h
  exact Machine.linked_of_main hb hq hT

theorem linked_of_listings (hb : 2 ≤ b) (hu : GeneratedKernels b α) (hl : 1/2 ≤ α)
    (hh : α ≤ 1) : Linked b α :=
  linked_of_stages hb (fun i => staged i (hu.uniform hh) hl)

theorem linked_strict (hb : 2 ≤ b) (ha : 1/2 < α) : Linked b α :=
  linked_of_stages hb (fun i => staged_strict i ha)

theorem variable_resolution (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : Curve b α :=
  (linked_of_listings hb hu hl hh).curve

theorem strict_resolution (hb : 2 ≤ b) (ha : 1/2 < α) : Curve b α :=
  (linked_strict hb ha).curve

theorem rational_selection (hb : 2 ≤ b) (u : ℚ) (hu : GeneratedKernels b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hh : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), ResolutionProfile b (u:ℝ) k q ∧ 0 < d ∧
      4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧ Selected b a d k q :=
  (linked_of_listings hb hu hl hh).rational hl hh

end BSV2.RAM.AtResolution
