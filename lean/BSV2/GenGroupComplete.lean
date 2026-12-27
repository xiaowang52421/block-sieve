import BSV2.GenGroupConjugate

/-! The interval from zero through both elementary operations of the last
tick acts by the full grouped Fourier family. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

variable [Fact (1<b)]
theorem entire (x : A) (i) :
    Sync.run (h.slice x 0 (2*(186*n x)) i) (186*n x) = (h.factors x i).mulVec := by
  have len : (h.list x).length = 2*(186*n x) := synchronize_len _ _
  rw [h.slice_act,sectionOf,← len,List.take_length,List.drop_zero]
  rfl

end Bundle.Kit

end BSV2.RAM.Gen
