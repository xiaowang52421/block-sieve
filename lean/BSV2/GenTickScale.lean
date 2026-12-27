import BSV2.GenTickBasic

/-! Inverse conjugation for a whole matching. The values of the
coefficient and its inverse are computed separately for each target. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {s : ∀ x, Equiv.Perm (I x)} {w v : ∀ x, I x → AdjoinRoot (Q x)}
  {M : ∀ x, Match (I x)} {z : ∀ x, AdjoinRoot (Q x)}
variable [Fact (1<b)]

theorem Book.Mates.scaler (h : D.Mates M) (u : D.Values E w) :
    D.Values E (fun x => (M x).scaler (w x)) := by
  intro B Δ f t i hi
  apply (Elt.ite (h t hi).blank (.one _) (u t hi)).congr
  intro y
  simp only [Match.scaler]
  cases (M (f y)).get (i y) <;> simp

theorem Tape.weighted_unit (e : UnitOps E) (hm : D.Mates M)
    (hw : D.Values E w) (h : ∀ x i, IsUnit (w x i)) :
    Tape D E (fun _ => 3) (fun x => (M x).weighted (w x)) := by
  let v x i := Ring.inverse (w x i)
  have hv : D.Values E v :=
    fun _ _ _ t _ hi => (hw t hi).inverse (e.scope t)
  have a := ((scale (hm.scaler hv)).seq (shear E hm)).seq (scale (hm.scaler hw))
  apply a.congr
  intro x a i
  simp only [Function.comp_apply,Match.weighted,Match.scaler,Match.act]
  cases he : (M x).get i with
  | none => simp
  | some j =>
    have h₀ := (M x).free _ _ he
    simp only [Option.isSome_some,ite_true,read_some,h₀,Option.isSome_none,
      Bool.false_eq_true,ite_false,one_mul,mul_add,← mul_assoc,v,Ring.mul_inverse_cancel _ (h x i)]

theorem Tape.weighted (e : UnitOps E) (hm : D.Mates M) (hw : D.Values E w) :
    Tape D E (fun _ => 6) (fun x => (M x).weighted (w x)) := by
  classical
  let p x i := ¬IsUnit (w x i)
  let v x i := if p x i then 1+w x i else w x i
  have hv : D.Values E v := by
    intro B Δ f t i hi
    have a := hw t hi
    exact Elt.ite (a.isUnit (e.scope t)).neg ((Elt.one _).add a) a
  have hu x i : IsUnit (v x i) := by
    by_cases h : p x i
    · rw [show v x i=1+w x i from ite_eq_left h]
      exact (e.1 x _).resolve_left h
    rw [show v x i=w x i from ite_eq_right h]
    exact Classical.byContradiction h
  have hc : D.Mates (fun x => (M x).mask (p x)) := by
    intro B Δ f t i hi
    apply (((hw t hi).isUnit (e.scope t)).neg.ite (hm t hi).calc (D.count.scope t)).congr
    intro y
    by_cases hg : IsUnit (w (f y) (i y)) <;> simp [p,hg,Match.mask,Book.pack,Book.scope]
  have k := (weighted_unit e hm hv hu).seq
    (weighted_unit e hc ((Elt.one E).neg.broadcast D) (fun _ _ => isUnit_one.neg))
  apply k.congr
  intro x a i
  rw [Match.pairwise_update]
  have he : (fun j => if p x j then v x j + -1 else v x j) = w x := by
    funext j
    by_cases h : p x j <;> simp [v,h]
  rw [he]

end BSV2.RAM.Gen
