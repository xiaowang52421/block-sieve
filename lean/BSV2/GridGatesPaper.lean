import BSV2.GridGatesInput
import BSV2.ShearEquivalence
import BSV2.GridRunOriginal

/-! Uniform gate bounds on the original tensor, with the base-ring transpose of the same circuit and arbitrary common support. -/
namespace BSV2.RAM.GridRun
open SparseCount Coding Row Finset Tensor Tensor.Padding
open Boundary (lanes chunks)
open Appendix.Gen.Emit.Bank Cost Filter
noncomputable section
variable {g p ν b e r h L n t k : ℕ} {α K : ℝ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

variable [Fact p.Prime] [NeZero (p^(ν+1))]

def GateBound (p ν : ℕ) (α K : ℝ) (k : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ (x : Input p ν) (L : ℕ) (ps : Layers x)
    (B : PowerVec (ZMod (p^(ν+1))) (AdjoinRoot x.Q) x.U),
    n₀ ≤ x.n → (∀ i, Nonempty (x.I i)) → 0 < x.U →
    x.UnpaddedBounds K k L (pieces1 ps) →
    Both x.r (B.expandMatrix (product (chain ps))) x.support (gateCost x α (scalarExponent k))

theorem gates_of_listing (k : ℕ) (hK : 0 ≤ K) (hl : 1/2 ≤ α) (hu : α ≤ 1)
    (U : GeneratedShear (p^(ν+1)) α) : GateBound p ν α K k := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1
    ((Input.scalar_bounds_eventually (ν:=ν) (Fact.out : p.Prime) α K k hl hu hK).and
      (ell_to_top.eventually (eventually_ge_atTop U.factor)))
  refine ⟨n₀,?_⟩
  intro x L ps B hn hi he hx
  obtain ⟨hs,hf⟩ := h₀ _ hn
  exact gates_of_bounds U x ps B hx (hs x L ps rfl hi he hx) hf

theorem gates_strict (p ν k : ℕ) [Fact p.Prime] [NeZero (p^(ν+1))]
    (hK : 0 ≤ K) (hl : 1/2 < α) (hu : α ≤ 1) : GateBound p ν α K k := by
  obtain ⟨U⟩ := prime_power_listing (Fact.out : p.Prime) ν hl
  exact gates_of_listing k hK hl.le hu U

end

end BSV2.RAM.GridRun
