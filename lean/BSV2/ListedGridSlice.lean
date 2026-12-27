import BSV2.ListedGridOriented
import BSV2.LunaMovesNetSliceAction

/-! Identify the numerical network on the selected addresses with the specified continuous subprogram, in either direction. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e}
  {C : Radix.Letters I} {ps : List (Piece I K)} {q : Finset (Fin G)}
  {d start N f a : ℕ} {sel : Fin d ≃ ↥q} {w : Mem}

abbrev volume (I : Fin G → Type) [∀ i, Fintype (I i)] {q : Finset (Fin G)}
    (sel : Fin d ≃ ↥q) := total (orderedAxes I sel)

def inputCode (C : Radix.Letters I) (sel : Fin d ≃ ↥q) (e : ℕ) :
    Selected I q × Fin e ≃ Fin (volume I sel) × Fin e :=
  (orderedCellEquiv sel e).trans (pairCode (fun i => C (sel i).val) e)

def sliceMatrix (B : PowerVec (ZMod b) K e) (ps : List (Piece I K)) (q : Finset (Fin G))
    (start N : ℕ) (rev : Bool) :=
  orient rev (B.expandMatrix (selectedProduct q (chain ((ps.drop start).take N))))

def Slice (W : UniformShear b α) (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (ps : List (Piece I K)) (sel : Fin d ≃ ↥q) (start N f a : ℕ) (w : Mem) :=
  Sequence W B (fun i => C (sel i).val)
    (fun i j => Sync.pieceSchedule ps (sel i).val (start+j)) N f a w

theorem Slice.correct (s : Slice W B C ps sel start N f a w)
    (hk : start+N≤ps.length) (rev : Bool) (v : Selected I q × Fin e → ZMod b)
    (x : Selected I q × Fin e) :
    (decode rev b e W.factor W.degree d (volume I sel) N f a w).run
        (v ∘ (inputCode C sel e).symm) (inputCode C sel e x) =
      (sliceMatrix B ps q start N rev).mulVec v x := by
  unfold Slice at s
  have h := (s.oriented rev).interpret
    (fun z => v ((orderedCellEquiv sel e).symm z)) (orderedCellEquiv sel e x)
  exact h.trans (synchronized_slice_action sel B ps start N hk rev v x)

theorem Slice.gates (s : Slice W B C ps sel start N f a w)
    (rev : Bool) (ha : 0≤α) (u L : ℕ) (hl : 2≤L) (he : e ≤ 2^(7*L^3)) (hn : N≤L^u) :
    ((decode rev b e W.factor W.degree d (volume I sel) N f a w).size : ℝ) ≤
      (volume I sel : ℝ)*e*((d:ℝ)+1)^α*(L:ℝ)^(denseTickExponent u W.factor) := by
  unfold Slice at s
  exact s.gates rev ha u L hl he hn

end

end BSV2.RAM.Gen.ListedGrid
