import BSV2.AppendixScaleChainMath

/-! A selected-axis tensor acts independently on every assignment to
the remaining axes. The identity holds before and after expansion in a
shared power basis. -/
namespace BSV2.Tensor.VDense
open Finset SparseCount
variable {G : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E]

abbrev Selected (I : Fin G → Type) (J : Finset (Fin G)) :=
  ∀ i : ↥J, I i.val

abbrev Rest (I : Fin G → Type) (J : Finset (Fin G)) :=
  ∀ i : {i : Fin G // i ∉ J}, I i.val

def splitAddress (J : Finset (Fin G)) : Address I ≃ Selected I J × Rest I J :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) I

def selectedProduct (J : Finset (Fin G)) (M : Family I E) :
    Matrix (Selected I J) (Selected I J) E :=
  fun x y => ∏ i : ↥J, M i.val (x i) (y i)

omit [∀ i, Fintype (I i)] in
theorem partial_entry (J : Finset (Fin G)) (M : Family I E) (x y : Address I) :
    partialOp M J x y =
      if (splitAddress J x).2 = (splitAddress J y).2 then
        selectedProduct J M (splitAddress J x).1 (splitAddress J y).1 else 0 := by
  classical
  have hs : (∏ i : ↥J, (if i.val ∈ J then M i.val else 1) (x i.val) (y i.val)) =
      selectedProduct J M (splitAddress J x).1 (splitAddress J y).1 := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [i.property, ite_true]
    rfl
  have hr : (∏ i : {i : Fin G // i ∉ J},
      (if i.val ∈ J then M i.val else 1) (x i.val) (y i.val)) =
      if (splitAddress J x).2 = (splitAddress J y).2 then 1 else 0 := by
    by_cases h : (splitAddress J x).2 = (splitAddress J y).2
    · simp only [h, ite_true]
      apply Finset.prod_eq_one
      intro i _
      have hi : x i.val = y i.val := congrFun h i
      simp only [i.property, ite_false, Matrix.one_apply, hi, ite_true]
    · simp only [h, ite_false]
      have he : ∃ i : {i : Fin G // i ∉ J}, x i.val ≠ y i.val := by
        by_contra! he
        exact h (funext he)
      obtain ⟨i,hi⟩ := he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp only [i.property, ite_false, Matrix.one_apply, hi])
  unfold partialOp
  rw [product_apply]
  change (∏ i, (if i ∈ J then M i else 1) (x i) (y i)) = _
  let f (i : Fin G) := (if i ∈ J then M i else 1) (x i) (y i)
  calc
    _ = (∏ i ∈ J, f i) * ∏ i ∈ Jᶜ, f i := (Finset.prod_mul_prod_compl J f).symm
    _ = (∏ i : ↥J, f i.val) * ∏ i : {i : Fin G // i ∉ J}, f i.val :=
      congrArg₂ (· * ·) (Finset.prod_subtype J (fun _ => Iff.rfl) f)
        (Finset.prod_subtype Jᶜ (by simp) f)
    _ = _ := by
      change (∏ i : ↥J, (if i.val ∈ J then M i.val else 1) (x i.val) (y i.val)) *
        (∏ i : {i : Fin G // i ∉ J}, (if i.val ∈ J then M i.val else 1) (x i.val) (y i.val)) = _
      calc
        _ = selectedProduct J M (splitAddress J x).1 (splitAddress J y).1 *
            (if (splitAddress J x).2 = (splitAddress J y).2 then 1 else 0) :=
          congrArg₂ (· * ·) hs hr
        _ = _ := by split <;> simp_all

end BSV2.Tensor.VDense
