import BSV2.AppendixOrthogonal

/-!
Realization of the two endpoint programs. The middle matrix has at most
one column-volume of support and therefore costs no recursive axis calls.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {l M : ℕ} [Fact l.Prime] {I K V : Type} [Fintype I] [DecidableEq I] [CommRing K]
  {v w : Vec l I} {H G : Space l I} {a : ZMod l}

namespace Cut

noncomputable def enter (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :=
  send F (S.layout M) (S.phase a)

noncomputable def exit (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :=
  receive F (S.layout M) (S.phase a)

noncomputable def bridge (F : Phase K l) (S : Cut v H) (T : Cut w G) (a : ZMod l) (j : Fin M) :=
  middle (S.layout M) (T.layout M) (S.sourceTone T a j) (T.sourceTone S a j)
    (coefficient F S T a j)

theorem fast_enter (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :
    Fast F (Fintype.card (Frame l M I)) (2*(Fintype.card I+1)) (enter F S a M) := by
  have hx := fast_send F (S.layout M) (S.phase a)
  rw [Space.both_card] at hx
  exact hx.mono (Nat.mul_le_mul_left _ H.rank_le)

theorem fast_exit (F : Phase K l) (S : Cut v H) (a : ZMod l) (M : ℕ) :
    Fast F (Fintype.card (Frame l M I)) (2*(Fintype.card I+1)) (exit F S a M) := by
  have hx := fast_receive F (S.layout M) (S.phase a)
  rw [Space.both_card] at hx
  exact hx.mono (Nat.mul_le_mul_left _ H.rank_le)

theorem fast_bridge (F : Phase K l) (S : Cut v H) (T : Cut w H.perp) (a : ZMod l) (j : Fin M) :
    Fast F (Fintype.card (Frame l M I)) 0 (bridge F S T a j) :=
  fast_middle F _ _ _ _ _ (linkKey S T j) (S.key_card T M) (link_inj F S T a j)

theorem routed (F : Phase K l) (S : Cut v H) (T : Cut w H.perp)
    (hv : dot v v=0) (hw : dot w w=0) (hs : avoids v H) (ht : avoids w H.perp)
    (ha : a ≠ 0) (j : Fin M) :
    cross F v w (j,a) = exit F T a M * (bridge F S T a j * enter F S a M) := by
  ext y x
  rw [cross_apply F v w j ha,exit,enter,bridge,factor_route,
      S.crossed T hv hw hs ht,χ_add,coefficient,parked_eq,parked_eq]
  split
  · rw [mul_assoc]
  · rw [zero_mul]

end Cut

variable [DecidableEq V]

theorem shared_nonzero (F : Phase K l) (r : Rect K V) (z : V → Vec l I)
    (hi : ∀ i, dot (z i) (z i)=0)
    (ho : ∀ i ∈ r.src, ∀ j ∈ r.dst, 1+dot (z i) (z j)=0) (ha : a≠0) :
    Nonempty (Shared F (fun (k : Fin M) i j => cross F (z i) (z j) (k,a)) r
      (2*(Fintype.card I+1))) := by
  let H := targetSpace z r
  have h1 : ∀ i ∈ r.src, avoids (z i) H := fun _ h => avoids_source ho h
  have h2 : ∀ j ∈ r.dst, avoids (z j) H.perp := fun _ h => avoids_target z h
  let S := fun i (h : i ∈ r.src) => Classical.choice (cut_exists H (hi i) (h1 i h))
  let T := fun j (h : j ∈ r.dst) => Classical.choice (cut_exists H.perp (hi j) (h2 j h))
  refine ⟨⟨fun i => if h : i ∈ r.src then Cut.enter F (S i h) a M else 1,
    fun j => if h : j ∈ r.dst then Cut.exit F (T j h) a M else 1,
    fun k i j => if h : i ∈ r.src ∧ j ∈ r.dst then
      Cut.bridge F (S i h.1) (T j h.2) a k else 1,?_,?_,?_,?_⟩⟩
  · intro i
    unfold endpointWork
    split
    · exact Cut.fast_enter .. 
    · exact fast_one _ le_rfl
  · intro j
    unfold endpointWork
    split
    · exact Cut.fast_exit .. 
    · exact fast_one _ le_rfl
  · intro k i j
    split
    · exact Cut.fast_bridge .. 
    · exact fast_one _ le_rfl
  · intro k i j hi' hj'
    simp only [dite_eq_left hi',dite_eq_left hj',dite_eq_left (And.intro hi' hj')]
    exact Cut.routed F (S i hi') (T j hj') (hi i) (hi j) (h1 _ hi') (h2 _ hj') ha k

theorem shared_all (F : Phase K l) (r : Rect K V) (z : V → Vec l I)
    (hi : ∀ i, dot (z i) (z i)=0)
    (ho : ∀ i ∈ r.src, ∀ j ∈ r.dst, 1+dot (z i) (z j)=0) (a : ZMod l) :
    Nonempty (Shared F (fun (k : Fin M) i j => cross F (z i) (z j) (k,a)) r
      (2*(Fintype.card I+1))) := by
  by_cases h : a=0
  · subst a
    refine ⟨⟨fun _ => 1,fun _ => 1,fun _ _ _ => 1,
      fun _ => (fast_one F le_rfl).mono (Nat.zero_le _),
      fun _ => (fast_one F le_rfl).mono (Nat.zero_le _),
      fun _ _ _ => fast_one F le_rfl,?_⟩⟩
    intro k i j _ _
    simp [cross]
  · exact shared_nonzero F r z hi ho h

end BSV2.Appendix
