import BSV2.LunaScaleGenericAxes

/-! Extend tensor factors to the padded grid and compare their actions. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount
variable {g G : ℕ} {I : Fin g → Type} {E : Type} [CommRing E]
variable (hg : g ≤ G)
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem prod_head {M : Type} [CommMonoid M] (f : Fin G → M)
    (hf : ∀ j, ¬ j.val < g → f j = 1) :
    (∏ j, f j) = ∏ i : Fin g, f (Fin.castLE hg i) := by
  let s := (univ : Finset (Fin g)).image (Fin.castLE hg)
  calc
    _ = ∏ j ∈ s, f j := by
      symm
      apply prod_subset (subset_univ _)
      intro j _ hj
      apply hf
      intro h
      apply hj
      exact mem_image.mpr ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩
    _ = _ := by
      dsimp [s]
      rw [prod_image]
      intro x _ y _ h
      exact Fin.ext (congrArg (fun z : Fin G => z.val) h)

noncomputable def padFamily (A : Family I E) (j : Fin G) : Matrix (Axis I j) (Axis I j) E :=
  if h : j.val < g then
    fun y x => A ⟨j.val,h⟩ (axisEquiv j h y) (axisEquiv j h x)
  else 1

omit [∀ i, Fintype (I i)] in
theorem padFamily_old (A : Family I E) (y x : Address (Axis I : Fin G → Type))
    (i : Fin g) :
    padFamily (G:=G) A (Fin.castLE hg i) (y (Fin.castLE hg i)) (x (Fin.castLE hg i)) =
      A i (lowerPoint hg y i) (lowerPoint hg x i) := by
  simp only [padFamily,show (Fin.castLE hg i).val < g from i.isLt,↓reduceDIte,lowerPoint]
  rfl

omit [∀ i, Fintype (I i)] in
theorem product_pad (A : Family I E) (y x : Address (Axis I : Fin G → Type)) :
    product (padFamily (G:=G) A) y x = product A (lowerPoint hg y) (lowerPoint hg x) := by
  change (∏ j, padFamily A j (y j) (x j)) = _
  rw [prod_head hg]
  · exact prod_congr rfl (fun i _ => padFamily_old hg A y x i)
  intro j h
  have he : y j = x j := @Subsingleton.elim _ (axisSubsingleton j h) _ _
  simp only [padFamily,h,↓reduceDIte,Matrix.one_apply,he,ite_true]

omit [∀ i, Fintype (I i)] in
theorem padFamily_one :
    padFamily (I:=I) (G:=G) (fun _ => (1 : Matrix _ _ E)) = fun _ => 1 := by
  funext j
  ext y x
  by_cases h : j.val < g
  · simp [padFamily,h,Matrix.one_apply,(axisEquiv (I:=I) j h).injective.eq_iff]
  · simp [padFamily,h]

theorem padFamily_mul (A B : Family I E) :
    padFamily (G:=G) (fun i => A i * B i) = fun j => padFamily A j * padFamily B j := by
  classical
  funext j
  ext y x
  by_cases h : j.val < g
  · simp only [padFamily,h,↓reduceDIte,Matrix.mul_apply]
    exact (Equiv.sum_comp (axisEquiv (I:=I) j h)
      (fun z => A ⟨j.val,h⟩ (axisEquiv j h y) z * B ⟨j.val,h⟩ z (axisEquiv j h x))).symm
  · simp [padFamily,h]

end BSV2.Tensor.Padding




