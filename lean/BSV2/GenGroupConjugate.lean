import BSV2.GenGroupGeometry

/-! Convert the appendix's packed global operator to the original expanded
matrix product by the same physical wiring in both directions. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable [Fact (1<b)]

theorem conjugate (x : A) {U L k : ℕ} (W : PowerVec (ZMod b) (AdjoinRoot (Q x)) U)
    (r : U=(Q x).natDegree)
    (eq : ∀ u i j, (E.basis x).rho u (Fin.cast r i) (Fin.cast r j)=W.rho u i j)
    (rev : Bool) (D : RAM.Rows b L k (N x) U) :
    Slice.global (E.basis x) (h.factors x) rev (D.relabel (h.sites x) r) =
      (D.act rev (W.expandMatrix (Z x).forwardMatrix)).relabel (h.sites x) r := by
  funext i j l
  exact Rows.conjugate r rev (h.expanded x W r eq) D i j l

end Bundle.Kit

end BSV2.RAM.Gen
