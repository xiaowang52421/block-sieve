import BSV2.AppendixSampleScript

/-! Correctness for exact templates, independent of any efficiency
certificate. The check instance also passes through the actual
scalar descent and the two odd-width address maps. -/
namespace BSV2.Appendix.Gen
open Kernel Matrix Tensor
variable {K X : Type} [CommRing K] [DecidableEq K] {l : ℕ} [NeZero l] {F : Phase K l}
  [Fintype X] [DecidableEq X] [Nonempty X] {A : Matrix X X K} {T : Template K l}

theorem Recipe.implements (R : Recipe F A) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (hT : Implements F T.code (chars F (Fin T.width))) (t : ℕ) :
    (R.table T hA hW t).Good (power A t).mulVec := by
  induction R generalizing t with
  | focal =>
    have hg := compile_good hA hW hT t
    exact ((hg.input (vecEquiv l t).symm).post (vecEquiv l t)).congr (tensor_eq F)
  | diag s v => exact scaling_good s v t
  | @mul X _ _ _ A B P Q hp hq =>
    exact ((hq t).seq (hp t)).congr (fun x i => congrFun (power_mulVec A B t x).symm i)
  | relabel P r s h =>
    rw [power_submatrix]
    exact (((h t).input (columnsEquiv s t).symm).post (columnsEquiv r t)).congr
      (fun x y => congrFun (submatrix_mulVec_equiv _ x _ _).symm y)
  | pad P h => exact passive_good h t

theorem shearTable_good (R : Paired F) (hA : 2 ≤ T.width) (hW : 1 ≤ T.rows)
    (hT : Implements F T.code (chars F (Fin T.width))) (k : ℕ) :
    (shearTable R T hA hW k).Good (shearPower k) := by
  rw [← shear_eq]
  exact extractWidth_good _ (interleave_good (R.implements hA hW hT _))

namespace Sample

theorem shear_ok (k : ℕ) : (shear k).Good (shearPower k) :=
  shearTable_good _ _ _ exact _

def table (k : ℕ) : ShearTable R k :=
  (((ScalarBlock.scalar (rankOne R)).expand (shear k)).pre (some ∘ Prod.fst)).post
    (fun y => (y,0))

theorem table_ok (k : ℕ) : (table k).Good (shearPower k) := by
  let D := rankOne R
  have hp := ((((ScalarBlock.scalar_good D).expand (shear_ok k)).input Prod.fst).post
      (fun y => (y,0)))
  exact hp.congr (fun x y => shear_coord D (x ∘ Prod.fst) y 0)

end Sample
end BSV2.Appendix.Gen
