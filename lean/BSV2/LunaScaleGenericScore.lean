import BSV2.LunaScaleGenericPiece

/-! Padding preserves integer scores, including on any chosen set of axes. -/
namespace BSV2.Tensor.Padding
open Finset SparseCount
variable {g G : ℕ} {I : Fin g → Type} [∀ i, Fintype (I i)]

noncomputable def padWeights (w : ∀ i, I i → ℤ) (j : Fin G) : Axis I j → ℤ :=
  if h : j.val < g then fun y => w ⟨j.val,h⟩ (axisEquiv j h y)
  else fun _ => 0

omit [∀ i, Fintype (I i)] in
theorem score_pad (hg : g ≤ G) (w : ∀ i, I i → ℤ) (J : Finset (Fin g))
    (y : Address (Axis I : Fin G → Type)) :
    score (padWeights w) (J.image (Fin.castLE hg)) y = score w J (lowerPoint hg y) := by
  classical
  unfold score
  rw [sum_image]
  · apply sum_congr rfl
    intro i _
    simp only [padWeights, show (Fin.castLE hg i).val < g from i.isLt,
      ↓reduceDIte, lowerPoint]
    rfl
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun z : Fin G => z.val) h)

theorem balanced_pad (w : ∀ i, I i → ℤ) (hw : Balanced w) :
    Balanced (padWeights (G:=G) w) where
  unit := by
    intro j y
    by_cases h : j.val < g
    · simpa only [padWeights, h, ↓reduceDIte] using
        hw.unit ⟨j.val,h⟩ (axisEquiv j h y)
    · simp [padWeights,h]
  center := by
    intro j
    by_cases h : j.val < g
    · simp only [padWeights,h,↓reduceDIte]
      exact (Equiv.sum_comp (axisEquiv (I:=I) j h) (w ⟨j.val,h⟩)).trans (hw.center _)
    · simp [padWeights,h]

theorem signAt_pad (P : Pairs I) :
    (fun j => signAt (padPairs (G:=G) P j)) = padWeights (fun i => signAt (P i)) := by
  funext j y
  by_cases h : j.val < g
  · simp only [padPairs,h,↓reduceDIte,pullPair_sign,padWeights]
  · simp only [padPairs,h,↓reduceDIte,padWeights]
    rfl

theorem pair_score_pad (hg : g ≤ G) (P : Pairs I) (J : Finset (Fin g))
    (y : Address (Axis I : Fin G → Type)) :
    score (fun j => signAt (padPairs P j)) (J.image (Fin.castLE hg)) y =
      score (fun i => signAt (P i)) J (lowerPoint hg y) := by
  rw [signAt_pad,score_pad]

end BSV2.Tensor.Padding


