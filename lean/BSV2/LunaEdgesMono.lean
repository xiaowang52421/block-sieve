import BSV2.LunaEdgesExit

/-! When a layer is monomial, the exceptional frontier is empty. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R] {G e β : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem luna_pick_empty {J : Type} [DecidableEq J] (u : J → R) :
    pick ∅ u = 0 := by
  funext j
  simp [pick]

theorem luna_pick_univ {J : Type} [Fintype J] [DecidableEq J] (u : J → R) :
    pick univ u = u := by
  funext j
  simp [pick]

theorem luna_pick_zero {J : Type} [DecidableEq J] (T : Finset J) :
    pick T (0 : J → R) = 0 := by
  funext j
  by_cases hj : j ∈ T <;> simp [pick,hj]

theorem goodMatrix_pick (P : Layer I) (A : Op I e R)
    (S : Finset (Address I)) (u : Cell I e → R) :
    pick (strip e (advance P β S)) ((goodMatrix P β A S).mulVec u) =
      (goodMatrix P β A S).mulVec u := by
  rw [goodMatrix_mulVec,good_supported]

omit [∀ i, DecidableEq (I i)] in
theorem mono_frontier {P : Layer I} (hs : P.shear = false) :
    strip e (abnormal P β) = ∅ := by
  rw [abnormal_empty hs]
  simp [strip]

theorem first_exit_forward_mono {P : Layer I} {A : Op I e R}
    (hs : P.shear = false) (ha : Supported P A)
    (Q : Op I e R) (β : ℕ) (S : Finset (Address I)) (u : Cell I e → R) :
    (Q*A).mulVec (pick (strip e S) u) = Q.mulVec ((goodMatrix P β A S).mulVec u) := by
  have hh := first_exit_forward_edges ha Q β S u
  dsimp only at hh
  rw [mono_frontier hs] at hh
  simp only [compl_empty,luna_pick_empty,Matrix.mulVec_zero,zero_add,add_zero] at hh
  rw [goodMatrix_pick] at hh
  exact hh

theorem first_exit_reverse_mono {P : Layer I} {A : Op I e R}
    (hs : P.shear = false) (ha : Supported P A)
    (Q : Op I e R) (β : ℕ) (S : Finset (Address I)) (v : Cell I e → R) :
    pick (strip e S) ((Q*A).transpose.mulVec v) =
      (goodMatrix P β A S).transpose.mulVec (Q.transpose.mulVec v) := by
  have hh := first_exit_reverse_edges ha Q β S v
  dsimp only at hh
  rw [mono_frontier hs] at hh
  simp only [compl_empty,luna_pick_empty,Matrix.mulVec_zero,
    zero_add,add_zero,luna_pick_zero] at hh
  rw [goodMatrix_transpose_pick] at hh
  exact hh

end BSV2.Row


