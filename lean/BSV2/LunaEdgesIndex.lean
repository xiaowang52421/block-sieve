import BSV2.Normal
import BSV2.LunaMovesDigits

/-! Numerical edge enumeration for the normal branch. -/
namespace BSV2.SparseCount
open Finset
variable {R : Type} [AddCommMonoid R] {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Sum along the enumerated canonical edges, retaining only a given destination. -/
theorem sum_code_hit (P : Layer I) (b : ℕ) (x y : Address I)
    (f : Address I → R) :
    (∑ d : Fin ((G+1)^b), if codeDecode d ∈ choices P b x then
      if next P x (codeDecode d) = y then f (next P x (codeDecode d)) else 0
      else 0) = if P.good b x y then f y else 0 := by
  rw [← successors_sum_index P x b (fun z => if z = y then f z else 0)]
  simp [successors]

end BSV2.SparseCount

