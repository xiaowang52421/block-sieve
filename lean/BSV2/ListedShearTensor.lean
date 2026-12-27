import BSV2.ListedShearRun

/-! The schedule is shared by all coordinates of an extension element. The decoded operator has the stated circuit cost on the base ring. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Bank
variable {b G K v t o k N V : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Layout I} {m : RAM.Mem} {α : ℝ}
noncomputable section

open Coding
variable {e : ℕ} {C : Radix.Letters I} {Q : Pairs I}
  {E : Type} [CommRing E] [Algebra (ZMod b) E]

def parallelPages (b v K e : ℕ) (C : Radix.Letters I) (m : Mem) (t o : ℕ)
    (x : Cell I e → ZMod b) (i : Cell I e) :=
  applyPage b v K C m t o (fun y => x (y,i.2)) i.1

variable [NeZero b] (U : UniformShear b α)

theorem parallelPages_action (B : PowerVec (ZMod b) E e)
    (h : Ledger (Layout.full C Q) m o) (hp : U.Pages t (denseK G (total I)) m) :
    parallelPages b U.factor (denseK G (total I)) e C m t o =
      (B.expandMatrix (product (pairFamily Q))).mulVec := by
  funext x
  rw [← full_lift_matrix C Q B x]
  funext i
  exact applyPage_eq U h hp (fun y => x (y,i.2)) i.1

theorem parallelPages_feasible (B : PowerVec (ZMod b) E e)
    (h : Ledger (Layout.full C Q) m o) (hp : U.Pages t (denseK G (total I)) m) :
    Feasible (parallelPages b U.factor (denseK G (total I)) e C m t o)
      (e * (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count) := by
  rw [parallelPages_action U B h hp]
  exact full_lift_feasible U C Q B

end

end BSV2.Appendix.Gen.Emit.Grid.LedgerView
