import BSV2.GenGroupLimits
import BSV2.GenGridDials
import BSV2.GenSegmentClock

/-! Choose the mathematical schedule once. Its fields have an
independent implementation by the issued clock, including every interval. -/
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

noncomputable def ticks := h.play.choose

theorem visible : h.atlas.Visible E (fun x => 186*n x) h.ticks :=
  h.play.choose_spec.1

theorem action (x : A) (i) :
    Sync.run (h.ticks x i) (186*n x) = ((h.part x).pieces (M x) (Z x) i).mulVec :=
  h.play.choose_spec.2 x i

noncomputable def list (x : A) := synchronize (h.ticks x) (186*n x)

theorem acts (x : A) :
    Tensor.chain (h.list x) = (h.part x).pieces (M x) (Z x) := by
  funext i
  exact Matrix.mulVec_injective ((synchronized_action _ _ i).trans (h.action x i))

theorem global (x : A) (y z : Fin (N x)) :
    Tensor.product (Tensor.chain (h.list x)) ((h.part x).label (M x) y)
      ((h.part x).label (M x) z) = (Z x).forwardMatrix y z := by
  rw [h.acts]
  exact (h.part x).group_identity (M x) (Z x) z y

noncomputable def slice (x : A) (a c : ℕ) (i) (r : ℕ) :=
  cutTick a c r (h.ticks x i r)

theorem slice_act (x : A) (a c : ℕ) (i) :
    Sync.run (h.slice x a c i) (186*n x) =
      (Tensor.chain (sectionOf a c (h.list x)) i).mulVec :=
  cut_action a c (h.ticks x) _ i

end Bundle.Kit

end BSV2.RAM.Gen
