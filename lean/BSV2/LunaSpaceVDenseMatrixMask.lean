import BSV2.LunaSpaceVDenseAdjoint

/-! Match the routed circuits with the selected global matrix in both directions. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount _root_.BSV2.Row Coding RAM.Planes
noncomputable section
variable {b G m e L : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (Q : Pairs I) (z : Fin m → Tags Q) {S : Finset (Address I)}
  {E : Type} [CommRing E] [Algebra (ZMod b) E] (A : PowerVec (ZMod b) E e)

omit [∀ i, Fintype (I i)] in
theorem kept_address (hs : stable Q S) (a : Address I) :
    (cubes Q a).1 ∈ kept Q S ↔ a ∈ S := by
  rw [keep_iff]
  have he : SparseCount.decode Q (cubes Q a).1 (cubes Q a).2 = a :=
    (cubes Q).symm_apply_apply a
  exact (hs _ (origin Q _) _).trans (iff_of_eq (congrArg (fun v => v ∈ S) he))

theorem globalAction_matrix (hs : stable Q S)
    (hz : ∀ q, q ∈ kept Q S ↔ q ∈ Set.range z)
    (x : Cell I e → V b L) (a : Address I) (j : Fin e) (l : Fin L) :
    globalAction Q z (fun v => x (v,j) l) a = if a ∈ S then
      (A.expandMatrix (product (pairFamily Q))).mulVec (fun v => x v l) (a,j) else 0 := by
  classical
  let q := (cubes Q a).1
  let v : Bits Q q := (cubes Q a).2
  have he : SparseCount.decode Q q v = a := (cubes Q).symm_apply_apply a
  have hq : q ∈ Set.range z ↔ a ∈ S := (hz q).symm.trans (kept_address Q hs a)
  change (if q ∈ Set.range z then onCube Q q (fun u => x (SparseCount.decode Q q u,j) l) v else 0) = _
  by_cases ha : a ∈ S
  · simp only [hq.mpr ha,ha,ite_true]
    have h := upper_eq Q q A x v j l
    rw [he] at h
    exact h
  · simp only [mt hq.mp ha,ha,ite_false]

theorem globalLower_matrix (hs : stable Q S)
    (hz : ∀ q, q ∈ kept Q S ↔ q ∈ Set.range z)
    (x : Cell I e → V b L) (a : Address I) (j : Fin e) (l : Fin L) :
    globalLower Q z (fun v => x (v,j) l) a = if a ∈ S then
      (A.expandMatrix (product (pairFamily Q))).transpose.mulVec (fun v => x v l) (a,j) else 0 := by
  classical
  let q := (cubes Q a).1
  let v : Bits Q q := (cubes Q a).2
  have he : SparseCount.decode Q q v = a := (cubes Q).symm_apply_apply a
  have hq : q ∈ Set.range z ↔ a ∈ S := (hz q).symm.trans (kept_address Q hs a)
  change (if q ∈ Set.range z then lowerCube Q q (fun u => x (SparseCount.decode Q q u,j) l) v else 0) = _
  by_cases ha : a ∈ S
  · simp only [hq.mpr ha,ha,ite_true]
    have h := lower_eq Q q A x v j l
    rw [he] at h
    exact h
  · simp only [mt hq.mp ha,ha,ite_false]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
