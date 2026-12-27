import BSV2.GenSeriesLoop
import BSV2.CodeLagrangeMatrix

/-! A truncated array suffices for each coefficient update because multiplication by a linear form never reads a higher coefficient. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

open Coding.Lagrange
variable [Fact (1<b)] {R : ∀ x, Polynomial (AdjoinRoot (Q x))} {x y : ∀ a, AdjoinRoot (Q a)}

def Coeffs (E : Ext Γ Q) (m : A → ℕ) (R : ∀ a, Polynomial (AdjoinRoot (Q a))) :=
  Values E m (fun a => (R a).coeff)

namespace Coeffs

omit [Fact (1<b)] in
theorem scope (h : Coeffs E m R) (t : Link Γ Δ f) :
    Coeffs (E.scope t) (fun a => m (f a)) (fun a => R (f a)) := Values.scope h t

theorem initial (E : Ext Γ Q) (m : A → ℕ) : Coeffs E m (fun _ => 1) := by
  apply Values.make
  intro B Δ f t j cj _
  exact (Elt.ite (cj.test (.const 0)) (.one _) (.zero _)).congr fun _ =>
    Polynomial.coeff_one.symm

omit [Fact (1<b)] in
theorem shift (h : Coeffs E m R) (ci : Calc Γ i) (hi : ∀ a, i a<m a) :
    Elt E (fun a => (X * R a).coeff (i a)) := by
  have ht := Values.get h (ci.sub (.const 1))
    (fun a => (Nat.sub_le _ _).trans_lt (hi a))
  exact (Elt.ite (ci.test (.const 0)) (.zero _) ht).congr fun _ =>
    (shift_coeff ..).symm

theorem grow (h : Coeffs E m R) (ops : UnitOps E) (cx : Elt E x) (cy : Elt E y) :
    Coeffs E m (fun a => extend (x a) (y a) (R a)) := by
  apply Values.make
  intro B Δ f t j cj hj
  have prev := h.scope t
  have sub := (prev.shift cj hj).sub ((cy.scope t).mul (Values.get prev cj hj))
  exact ((((cx.sub cy).inverse ops).scope t).mul sub).congr fun _ => (extend_coeff ..).symm

end Coeffs

end BSV2.RAM.Gen
