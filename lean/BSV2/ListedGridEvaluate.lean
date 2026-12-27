import BSV2.ListedGridSequence
import BSV2.ListedShearTensor
import BSV2.LunaMovesVDenseSequence
import BSV2.LunaReachVDenseBoundsPoly

/-! A numerical decoder uses only the saved words, public dimensions and two fixed bank constants. Each decoded tick has the advertised matrix and gate count. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e}
  {C : Radix.Letters I} {T : ∀ i, ℕ → Sync.Tick K (I i)}
  {N f a : ℕ} {w : Mem}

def pageBase (factor degree g f V e a i : ℕ) :=
  a+(Bank.size factor (denseK g V)+steps factor (denseK g V) degree)+i*tickWords g f V e

def applyTick (b e factor degree f a : ℕ) (C : Radix.Letters I) (w : Mem) (i : ℕ) :=
  let r := pageBase factor degree G f (total I) e a i
  LedgerView.parallelPages b factor (denseK G (total I)) e C w a (densePos r G f (total I)) ∘
    applyMono b e C (r+denseLen G f (total I)) w

theorem Sequence.tick (s : Sequence W B C T N f a w) (i : ℕ) (hi : i<N) :
    applyTick b e W.factor W.degree f a C w i = (tickOp B T i).mulVec := by
  have ht := s.2 i hi
  exact (congrArg₂ Function.comp
    (LedgerView.parallelPages_action W B ht.1 s.1) ht.2.action).trans (two_step B T i)

theorem Sequence.tick_cost (s : Sequence W B C T N f a w) (i : ℕ) (hi : i<N) :
    Feasible (applyTick b e W.factor W.degree f a C w i)
      (tickSize W e C (fun j => T j i)) := by
  have ht := s.2 i hi
  exact (ht.2.cost.seq (LedgerView.parallelPages_feasible W B ht.1 s.1)).congr
    (fun _ _ => rfl)

def applySequence (b e factor degree N f a : ℕ) (C : Radix.Letters I) (w : Mem) :=
  play (applyTick b e factor degree f a C w) N

theorem Sequence.action (s : Sequence W B C T N f a w) :
    applySequence b e W.factor W.degree N f a C w =
      (B.expandMatrix (product (chain (Sync.synchronize T N)))).mulVec :=
  play_eq B T _ N s.tick

theorem Sequence.cost (s : Sequence W B C T N f a w) :
    Feasible (applySequence b e W.factor W.degree N f a C w)
      (ticksSize W e C (fun k j => T j k) N) :=
  play_feasible _ (fun k => tickSize W e C (fun j => T j k)) N s.tick_cost

end

end BSV2.RAM.Gen.ListedGrid
