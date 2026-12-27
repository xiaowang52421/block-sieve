import BSV2.LunaSelectPortion

/-! The two strict tails form the exceptional set for a shear. -/
namespace BSV2.Coding
open Finset SparseCount
variable {G e β : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem strip_tails (P : Layer I) (hs : P.shear = true) (β : ℕ) :
    Disjoint (strip e (above P.w univ β)) (strip e (above (signed P.w true) univ β)) ∧
      strip e (above P.w univ β) ∪ strip e (above (signed P.w true) univ β) =
        strip e (abnormal P β) := by
  have hd : Disjoint (above P.w univ β) (above (signed P.w true) univ β) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [above,mem_filter] at hx
    rw [above,mem_filter,signed_true,score_neg] at hy
    omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (strip_mem.mp hx) (strip_mem.mp hy)
  · apply Finset.ext
    intro x
    simp only [mem_union,strip_mem]
    exact (abnormal_iff hs).symm

end BSV2.Coding

