import BSV2.GenTickPartial

/-! The port and its transpose are generated from the same
injection. Off-image entries of the transpose are skipped. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {j : ∀ x, I x ↪ J x} {w : ∀ x, I x → AdjoinRoot (Q x)}
  [∀ x, Fintype (I x)]

theorem Book.Sends.pull (hj : D.Sends U (fun x => j x)) (hw : D.Values E w) :
    U.Values E (fun x i => BSV2.read (w x) (inverseAt (j x) i)) := by
  intro B Δ f t i hi
  have h := (hj.scope t).preimage (r:=fun y => j (f y)) hi
  apply Elt.cases h.blank
  · intro C Θ g u e
    exact (Elt.zero (E.scope (t.trans u))).congr fun y => by simp [e y]
  intro C Θ g u e
  choose k hk using fun y => Option.ne_none_iff_exists'.mp (e y)
  exact (hw (t.trans u) ((h.scope u).item hk)).congr fun y => by simp [hk y]

namespace Tape
variable [Fact (1<b)]

omit [∀ x, Fintype (I x)] in
theorem takeAdd [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    (e : UnitOps E) (hj : D.Sends U (fun x => j x)) (hw : D.Values E w) :
    Tape (U.sum D) E (fun _ => 6) (fun x => increment (Sync.take (j x) (w x))) := by
  refine partialAdd (r:=fun x i => some (j x i)) e
    (fun _ _ _ t _ hi => (hj t hi).some) ?_ hw ?_
  · intro x i k a hi hk
    exact (j x).injective (Option.some.inj (hi.trans hk.symm))
  intro x i k
  simp [Sync.take]

theorem putAdd [∀ x, DecidableEq (I x)] [∀ x, DecidableEq (J x)]
    (e : UnitOps E) (hj : D.Sends U (fun x => j x)) (hw : D.Values E w) :
    Tape (D.sum U) E (fun _ => 6) (fun x => increment (Sync.take (j x) (w x)).transpose) := by
  refine partialAdd (r:=fun x => inverseAt (j x)) e
    (fun _ _ _ t _ hi => (hj.scope t).preimage (r:=fun y => j _) hi)
    ?_ (hj.pull (j:=j) hw) ?_
  · intro x i k a hi hk
    exact ((inverseAt_iff ..).mp hi).symm.trans ((inverseAt_iff ..).mp hk)
  intro x i k
  by_cases he : j x k=i
  · simp [Sync.take,(inverseAt_iff ..).mpr he,he]
  rw [ite_eq_right (mt (inverseAt_iff ..).mp he), Matrix.transpose_apply,Sync.take,
    Matrix.of_apply,ite_eq_right he]

theorem diagAdd [∀ x, DecidableEq (I x)] (e : UnitOps E) (hw : D.Values E w) :
    Tape (D.sum D) E (fun _ => 6) (fun x => increment (Matrix.diagonal (w x))) := by
  refine partialAdd (r:=fun _ => some) e (fun _ _ _ _ _ hi => hi.some) ?_ hw ?_
  · intro _ _ _ _ hi hj
    exact Option.some.inj (hi.trans hj.symm)
  intro x i k
  simp [Matrix.diagonal_apply]

end Tape

end BSV2.RAM.Gen
