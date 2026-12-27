import BSV2.LunaEdgesReverse
import BSV2.Adjoint

/-! First-exit decompositions in both execution directions. -/
namespace BSV2.Row
open SparseCount Coding Finset
variable {R : Type} [CommRing R] {G e β : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem luna_pair_add_right {J : Type} [Fintype J] (u v w : J → R) :
    pairing u (v+w) = pairing u v + pairing u w := by
  simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]

theorem luna_pair_pick_right {J : Type} [Fintype J] [DecidableEq J]
    (T : Finset J) (u v : J → R) :
    pairing u (pick T v) = pairing (pick T u) v :=
  (pick_pair T u v).symm

theorem luna_pair_mul_right {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J R) (u v : J → R) :
    pairing u (M.transpose.mulVec v) = pairing v (M.mulVec u) :=
  (pairing_swap _ _).trans (transpose_pair M v u)

theorem goodMatrix_transpose_pick (P : Layer I) (A : Op I e R)
    (S : Finset (Address I)) (w : Cell I e → R) :
    (goodMatrix P β A S).transpose.mulVec (pick (strip e (advance P β S)) w) =
      (goodMatrix P β A S).transpose.mulVec w := by
  apply pairing_ext
  intro u
  calc
    _ = pairing (pick (strip e (advance P β S)) w)
          ((goodMatrix P β A S).mulVec u) :=
      luna_pair_mul_right _ _ _
    _ = pairing w (pick (strip e (advance P β S))
          ((goodMatrix P β A S).mulVec u)) := pick_pair _ _ _
    _ = pairing w ((goodMatrix P β A S).mulVec u) := by
      rw [goodMatrix_mulVec,good_supported]
    _ = _ := (luna_pair_mul_right _ _ _).symm

/-- Split the forward action into exceptional input, exceptional output, and
    the normal edges. The latter is already supported on the next frontier. -/
theorem first_exit_forward_edges {P : Layer I} {A : Op I e R} (ha : Supported P A)
    (Q : Op I e R) (β : ℕ) (S : Finset (Address I)) (u : Cell I e → R) :
    let T := strip e (abnormal P β)
    let X := strip e S
    let Y := strip e (advance P β S)
    (Q*A).mulVec (pick X u) =
      (Q*A).mulVec (pick T (pick X u)) +
      Q.mulVec (pick T (A.mulVec (pick Tᶜ (pick X u)))) +
      Q.mulVec (pick Y ((goodMatrix P β A S).mulVec u)) := by
  dsimp only
  rw [goodMatrix_mulVec,good_supported,good_eq ha]
  let T := strip e (abnormal P β)
  let y := pick (strip e S) u
  calc
    _ = (Q*A).mulVec (pick T y + pick Tᶜ y) := by rw [pick_split]
    _ = (Q*A).mulVec (pick T y) + Q.mulVec
          (pick T (A.mulVec (pick Tᶜ y)) + pick Tᶜ (A.mulVec (pick Tᶜ y))) := by
      rw [pick_split T (A.mulVec (pick Tᶜ y)),Matrix.mulVec_add,Matrix.mulVec_mulVec]
    _ = _ := by rw [Matrix.mulVec_add,add_assoc]

/-- The dual split reads the same two exceptional projections in reverse
    order and sends the normal contribution through the transposed edge matrix. -/
theorem first_exit_reverse_edges {P : Layer I} {A : Op I e R} (ha : Supported P A)
    (Q : Op I e R) (β : ℕ) (S : Finset (Address I)) (v : Cell I e → R) :
    let T := strip e (abnormal P β)
    let X := strip e S
    let Y := strip e (advance P β S)
    pick X ((Q*A).transpose.mulVec v) =
      pick X (pick T ((Q*A).transpose.mulVec v) +
        pick Tᶜ (A.transpose.mulVec (pick T (Q.transpose.mulVec v)))) +
      (goodMatrix P β A S).transpose.mulVec (pick Y (Q.transpose.mulVec v)) := by
  dsimp only
  apply pairing_ext
  intro u
  calc
    _ = pairing v ((Q*A).mulVec (pick (strip e S) u)) := by
      rw [luna_pair_pick_right,luna_pair_mul_right]
    _ = pairing v
          ((Q*A).mulVec (pick (strip e (abnormal P β)) (pick (strip e S) u)) +
            Q.mulVec (pick (strip e (abnormal P β))
              (A.mulVec (pick (strip e (abnormal P β))ᶜ (pick (strip e S) u)))) +
            Q.mulVec (pick (strip e (advance P β S)) ((goodMatrix P β A S).mulVec u))) :=
      congrArg (pairing v) (first_exit_forward_edges ha Q β S u)
    _ = _ := by
      simp only [luna_pair_add_right,luna_pair_pick_right,luna_pair_mul_right]
      simp only [pick_pair,transpose_pair]

end BSV2.Row



