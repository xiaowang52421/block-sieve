import BSV2.LunaScaleVDenseSplit

/-! Expanded, oriented actions decompose as independent selected-axis
slices. This also covers a transpose and a single extension basis. -/
namespace BSV2.Tensor.VDense
open Finset SparseCount
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
variable {G U b : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {E : Type} [CommRing E] [Algebra (ZMod b) E]

def splitCell (J : Finset (Fin G)) :
    (Address I × Fin U) ≃ ((Selected I J × Fin U) × Rest I J) where
  toFun x := (((splitAddress J x.1).1,x.2),(splitAddress J x.1).2)
  invFun x := ((splitAddress J).symm (x.1.1,x.2),x.1.2)
  left_inv := by
    rintro ⟨x,k⟩
    simp
  right_inv := by
    rintro ⟨⟨x,k⟩,y⟩
    simp

omit [∀ i, Fintype (I i)] in
theorem expanded_entry (W : PowerVec (ZMod b) E U)
    (J : Finset (Fin G)) (M : Family I E) (x y : Address I × Fin U) :
    W.expandMatrix (partialOp M J) x y =
      if (splitCell (U:=U) J x).2 = (splitCell J y).2 then
        W.expandMatrix (selectedProduct J M) ((splitCell J x).1) ((splitCell J y).1)
      else 0 := by
  classical
  change W.rho (partialOp M J x.1 y.1) x.2 y.2 =
    if (splitAddress J x.1).2 = (splitAddress J y.1).2 then
      W.rho (selectedProduct J M (splitAddress J x.1).1 (splitAddress J y.1).1) x.2 y.2
    else 0
  have he := congrArg (fun a : E => W.rho a x.2 y.2) (partial_entry J M x.1 y.1)
  by_cases h : (splitAddress J x.1).2 = (splitAddress J y.1).2
  · simpa only [h,ite_true] using he
  · simpa only [h,ite_false,PowerVec.rho_zero] using he

private theorem block_action {X A B R : Type} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq B] [CommRing R] (e : X ≃ A × B) (M : Matrix A A R) (N : Matrix X X R)
    (h : ∀ x y, N x y = if (e x).2 = (e y).2 then M (e x).1 (e y).1 else 0)
    (v : X → R) (x : X) :
    N.mulVec v x = M.mulVec (fun a => v (e.symm (a,(e x).2))) (e x).1 := by
  classical
  change (∑ y, N x y * v y) = ∑ a, M (e x).1 a * v (e.symm (a,(e x).2))
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [h,Equiv.apply_symm_apply,ite_mul,zero_mul]
  simp

def orient {A R : Type} (rev : Bool) (M : Matrix A A R) :=
  if rev then M.transpose else M

theorem action (W : PowerVec (ZMod b) E U) (J : Finset (Fin G)) (M : Family I E)
    (rev : Bool) (v : Address I × Fin U → ZMod b) (x : Address I × Fin U) :
    (oriented rev (W.expandMatrix (partialOp M J))).mulVec v x =
      (orient rev (W.expandMatrix (selectedProduct J M))).mulVec
        (fun a => v ((splitCell J).symm (a,(splitCell J x).2))) (splitCell J x).1 := by
  classical
  apply block_action (splitCell J)
  intro a c
  cases rev
  · exact expanded_entry W J M a c
  · change W.expandMatrix (partialOp M J) c a =
      if (splitCell J a).2 = (splitCell J c).2 then
        W.expandMatrix (selectedProduct J M) (splitCell J c).1 (splitCell J a).1 else 0
    simpa only [eq_comm (a:=(splitCell J a).2)] using expanded_entry W J M c a

end BSV2.Tensor.VDense
