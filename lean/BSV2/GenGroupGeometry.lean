import BSV2.GenGroupLookup
import BSV2.RAMBatchConjugate

/-! The abstract site bijection, its address encoding and the expanded
Fourier matrix share one enumeration of the factors. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

noncomputable def sites (x : A) := (h.part x).label (M x)

theorem index_eq (x : A) :
    h.index x = (h.sites x).trans (Radix.code (h.keys x)) := rfl

variable [Fact (1<b)]

noncomputable def factors (x : A) := Tensor.chain (h.list x)

theorem local_run (x : A) (i) :
    Sync.run (h.ticks x i) (186*n x) = (h.factors x i).mulVec := by
  unfold factors
  rw [h.acts]
  exact h.action x i

theorem expanded (x : A) {U : ℕ} (W : PowerVec (ZMod b) (AdjoinRoot (Q x)) U)
    (r : U=(Q x).natDegree)
    (eq : ∀ u i j, (E.basis x).rho u (Fin.cast r i) (Fin.cast r j)=W.rho u i j)
    (i j : Fin (N x) × Fin U) :
    (E.basis x).expandMatrix (Tensor.product (h.factors x))
      (Rows.wires (h.sites x) r i) (Rows.wires (h.sites x) r j) =
        W.expandMatrix (Z x).forwardMatrix i j := by
  change (E.basis x).rho (Tensor.product (Tensor.chain (h.list x))
    ((h.part x).label (M x) i.1) ((h.part x).label (M x) j.1))
    (Fin.cast r i.2) (Fin.cast r j.2) = W.rho ((Z x).forwardMatrix i.1 j.1) i.2 j.2
  rw [h.global,eq]

end Bundle.Kit

end BSV2.RAM.Gen
