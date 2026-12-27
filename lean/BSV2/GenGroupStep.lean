import BSV2.GenGroupPeel

/-! One component of a tensor product, using the remaining axes as
restorable workspace. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}

namespace Bundle

abbrev Axes (M : ∀ x, Moduli (I x) (N x)) (Q : A → (ZMod b)[X]) :=
  ∀ x, Axial (fun j => Fin ((M x).q j)) (AdjoinRoot (Q x))

theorem step [Fact (1<b)] (M : ∀ x, Moduli (I x) (N x))
    (c : Calc Γ N) (s : Short Γ.toFrame N) (L : Axes M Q) (i : ∀ x, I x)
    (cq : Calc Γ (fun x => (M x).q (i x))) (sq : Short Γ.toFrame (fun x => (M x).q (i x)))
    (ht : ∀ x, 3≤Fintype.card (I x)) (cn : Calc Γ n) (hn : ∀ x, 0<n x)
    (h : Room (Book.fin cq sq) E n (fun x => 16*(M x).q (i x))
      (fun x => (L x (i x)).mulVec)) :
    Tape (letters M c s) E (fun x => 31*n x)
      (fun x => (axisProduct (L x) {i x}).mulVec) := by
  let ct := c.quot cq (fun x => ((M x).prime (i x)).pos)
  let st := s.mono (fun x => Nat.div_le_self (N x) ((M x).q (i x)))
  let U := letters (fun x => tail (M x) (i x)) ct st
  let e x := peelAxis (fun j => Fin ((M x).q j)) (i x)
  have w := h.fibres cn hn U (fun x => tail_large (M x) (i x) (ht x))
  have z := peel M c s i cq sq
  apply (w.transport (e:=fun x => (e x).symm) (z.symm (r:=e))).congr
  intro x y j
  exact congrFun (congrFun (axis_fibres (L x) (i x)).symm y) j

end Bundle

end BSV2.RAM.Gen
