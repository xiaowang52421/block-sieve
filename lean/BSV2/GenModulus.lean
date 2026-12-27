import BSV2.GenExt

/-! A generator for coordinates of the root and reduction by a
monic polynomial. This works over rings with zero divisors. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {v w : ∀ x, AdjoinRoot (Q x)}

namespace Elt

theorem scalar (E : Ext Γ Q) {a : A → ZMod b} (h : Residue Γ a) :
    Elt E (fun x => of (Q x) (a x)) := by
  apply make
  intro B Δ f p i ci _
  exact (Residue.ite (ci.test (.const 0)) (h.scope p) (.const 0)).congr
    fun y => (coord.scalar (E.monic _) _ (E.pos (f y)) _).symm

theorem one (E : Ext Γ Q) : Elt E (fun _ => 1) :=
  (scalar E (.const 1)).congr fun _ => map_one _

theorem shift (h : Elt E v) : Elt E (fun x => v x * root (Q x)) := by
  apply make
  intro B Δ f p i ci hi
  have hl x : (Q x).natDegree-1 < (Q x).natDegree := Nat.sub_lt (E.pos _) Nat.one_pos
  have top := h.get (E.degree.sub (.const 1)) hl
  have right := (top.scope p).mul ((E.coeff.scope p).get ci hi)
  have left : Residue Δ (fun y =>
      if i y=0 then 0 else coord (E.monic (f y)) (v (f y)) (i y-1)) := by
    apply Residue.branch (ci.test (.const 0))
    · intro C Θ g q _
      exact .const _
    intro C Θ g q _
    exact (h.scope (p.trans q)).get ((ci.sub (.const 1)).scope q)
      fun z => (Nat.sub_le ..).trans_lt (hi _)
  exact (left.sub right).congr fun y => (coord.shift (E.monic _) (E.pos (f y)) _ _).symm

theorem gen (E : Ext Γ Q) : Elt E (fun x => root (Q x)) :=
  (one E).shift.congr fun _ => one_mul _

theorem nonzero (h : Elt E v) : Detect Γ (fun x => v x ≠ 0) := by
  have H : Detect Γ (fun x => ∃ i<(Q x).natDegree, coord (E.monic x) (v x) i ≠ 0) := by
    apply E.degree.some E.small
    intro B Δ f p i ci hi
    exact (((h.scope p).get ci hi).test (.const 0)).neg
  exact H.congr fun _ => (coord.nonzero ..).symm

theorem isZero (h : Elt E v) : Detect Γ (fun x => v x = 0) :=
  h.nonzero.neg.congr fun _ => not_not

theorem test (h : Elt E v) (k : Elt E w) : Detect Γ (fun x => v x=w x) :=
  (h.sub k).isZero.congr fun _ => sub_eq_zero

end Elt
end BSV2.RAM.Gen
