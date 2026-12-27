import BSV2.LunaRateGenericPortion

/-! The exact command clock obeys the same bound for any admissible
portion, independently of the particular table or word generator. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit

variable {b B L l a G F U n k R D j ell q X A₀ : ℕ} {α : ℝ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {E : Type} {P : Bank.Plan b}

theorem generic_exactTime_bound (mode : Slice) (w : ∀ i, I i → ℤ)
    (h : Slice.Bounds P B L l a G F (Grid.total I) U n k R D j ell)
    (hE : Envelope b G F (Grid.total I) U (2*n) X)
    (hp : Bank.Paid P A₀ α) (hα : 0 ≤ α) (hℓ : 1 ≤ ell)
    (hcost : (2*n)*adjustedRate b U A₀ ≤ ell^q)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    (mode.exactTime P A w a F U n k D j ell : ℝ) ≤
      2*(Grid.total I:ℝ)*(X:ℝ)^37 + 53*(k:ℝ)*U*(Grid.total I) +
        77*(k:ℝ)*U*(mode.sites w (chunk G D j) ell).card*
          ((ell:ℝ)^q*(((mode.axes (chunk G D j)).card:ℝ)+1)^α) := by
  have ht := mode.portion_bound w h hp hα hcost A
  exact (Nat.cast_le.mpr ht).trans (generic_portion_bound hE hα hℓ)

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

