import BSV2.ListedGridRepresents
import BSV2.ListedGridEvaluate
import BSV2.LunaScaleNetOrdinal
import BSV2.LunaSpaceNetOrdinal
import BSV2.LunaRateNetAdj

/-! The decoder constructs a concrete base-ring network from numbers and memory words alone. The proofs may refer to the axis alphabets, but the decoding procedure does not. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e}
  {C : Radix.Letters I} {T : ∀ i, ℕ → Sync.Tick K (I i)}
  {N f a : ℕ} {w : Mem}

def pairCode (C : Radix.Letters I) (e : ℕ) :
    Cell I e ≃ Fin (total I) × Fin e :=
  (Radix.code C).prodCongr (Equiv.refl _)

def ordinalTick (b e factor degree g V f a : ℕ) (w : Mem) (i : ℕ) :=
  let r := pageBase factor degree g f V e a i
  (ordinalMono b e V (r+denseLen g f V) w (fun t => rowNet b e t w)).seq
    (LedgerView.ordinalPages b factor (denseK g V) e V w a (densePos r g f V))

def forward (b e factor degree g V N f a : ℕ) (w : Mem) :=
  Net.playNet (ordinalTick b e factor degree g V f a w) N

def decode (rev : Bool) (b e factor degree g V N f a : ℕ) (w : Mem) :=
  ordinalOrient rev (forward b e factor degree g V N f a w)

omit [Fact (1<b)] [∀ i, DecidableEq (I i)] in
theorem MonoList.represents {D : ∀ i, Sync.Tick K (I i)} (h : MonoList B C D a w) :
    Represents (pairCode C e)
      (ordinalMono b e (total I) a w (fun t => rowNet b e t w)) (applyMono b e C a w) := by
  have he := run_monoNet C a w (fun t => rowNet b e t w) (fun y => (h y).2.2.2.1)
  intro x y
  exact (run_ordinalMono C a w (fun t => rowNet b e t w) x y.1 y.2).trans
    (congrFun (congrFun he _) _)

omit [Fact (1<b)] [∀ i, DecidableEq (I i)] in
theorem MonoList.size {D : ∀ i, Sync.Tick K (I i)} (h : MonoList B C D a w) :
    (ordinalMono b e (total I) a w (fun t => rowNet b e t w)).size ≤ total I * rowCount e :=
  (size_ordinalMono C a w (fun t => rowNet b e t w)).le.trans
    (size_monoNet C a w _ (fun y => (h y).2.2.2.2))

omit [∀ i, DecidableEq (I i)] in
theorem pages_represent (b v K e t o : ℕ) (C : Radix.Letters I) (m : Mem) :
    Represents (pairCode C e) (LedgerView.ordinalPages b v K e (total I) m t o)
      (LedgerView.parallelPages b v K e C m t o) := by
  intro x y
  have e' := LedgerView.parallelNet_run (b:=b) (v:=v) (K:=K) (e:=e) (t:=t) (o:=o) C m
  exact (LedgerView.ordinalPages_run (v:=v) (K:=K) (t:=t) (o:=o) C m x y.1 y.2).trans
    (congrFun (congrFun e' _) _)

theorem Sequence.represents_tick (s : Sequence W B C T N f a w) (i : ℕ) (hi : i<N) :
    Represents (pairCode C e)
      (ordinalTick b e W.factor W.degree G (total I) f a w i)
      (applyTick b e W.factor W.degree f a C w i) :=
  (s.2 i hi).2.represents.seq (pages_represent _ _ _ _ _ _ _ _)

theorem Sequence.size_tick (s : Sequence W B C T N f a w) (i : ℕ) (hi : i<N) :
    (ordinalTick b e W.factor W.degree G (total I) f a w i).size ≤
      tickSize W e C (fun j => T j i) := by
  have h := s.2 i hi
  unfold ordinalTick
  dsimp only
  rw [Net.size_seq,LedgerView.ordinalPages_size C rfl w]
  exact Nat.add_le_add h.2.size
    (LedgerView.size_parallelNet_full W C _ h.1 s.1).le

theorem Sequence.represents (s : Sequence W B C T N f a w) :
    Represents (pairCode C e) (forward b e W.factor W.degree G (total I) N f a w)
      (B.expandMatrix (product (chain (Sync.synchronize T N)))).mulVec := by
  rw [← s.action]
  exact Represents.play N s.represents_tick

theorem Sequence.forward_size (s : Sequence W B C T N f a w) :
    (forward b e W.factor W.degree G (total I) N f a w).size ≤
      ticksSize W e C (fun i j => T j i) N := by
  rw [forward,Net.size_playNet]
  exact Finset.sum_le_sum (fun i hi => s.size_tick i (Finset.mem_range.mp hi))

end

end BSV2.RAM.Gen.ListedGrid
