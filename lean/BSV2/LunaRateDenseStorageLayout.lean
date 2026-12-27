import BSV2.ListedGridExtract

/-! The emitted representation consists of a five-word header, one shared bank,
and a rectangular sequence of ticks. Copies can be read without their origin. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid BSV2.Appendix.Gen.Emit.Bank
open BSV2.Appendix.Product.Tape.Fixed BSV2.RAM SparseCount Tensor
open Polynomial AdjoinRoot

noncomputable section

variable {b G e : ℕ} [Fact (1 < b)] {α : ℝ}
  {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {W : UniformShear b α} {B : PowerVec (ZMod b) K e} {C : Radix.Letters I}
  {ps : List (Piece I K)} {axes : Finset (Fin G)} {d : ℕ} {sel : Fin d ≃ ↥axes}
  {start N f : ℕ} {m w : Mem}

/-- The complete relocatable object. Its tick data starts after the shared bank. -/
def Layout (W : UniformShear b α) (B : PowerVec (ZMod b) K e) (C : Radix.Letters I)
    (ps : List (Piece I K)) (sel : Fin d ≃ ↥axes) (start N f a : ℕ) (w : Mem) :=
  Header d f (volume I sel) e N a w ∧ Slice W B C ps sel start N f 0 (Flat.atBase (a+5) w)

/-- Every copy of the emitted prefix has the same header and pages at address zero. -/
theorem copy_layout {a : ℕ}
    (s : Saved (a+(5+sequenceLength W d f (volume I sel) e N))
      (fun v => Header d f (volume I sel) e N a v ∧ Slice W B C ps sel start N f (a+5) v) w)
    (hm : ∀ i < 5+sequenceLength W d f (volume I sel) e N, m i=w (a+i)) :
    Layout W B C ps sel start N f 0 m := by
  have hh := s.self.1
  have md : m 0=d := (hm 0 (by omega)).trans (by simpa only [Nat.add_zero] using hh.1)
  have mf : m 1=f := (hm 1 (by omega)).trans hh.2.1
  have mv : m 2=volume I sel := (hm 2 (by omega)).trans hh.2.2.1
  have me : m 3=e := (hm 3 (by omega)).trans hh.2.2.2.1
  have mn : m 4=N := (hm 4 (by omega)).trans hh.2.2.2.2
  refine ⟨?_,?_⟩
  · simpa only [Header, Nat.zero_add] using (show Header d f (volume I sel) e N 0 m from
      ⟨md,mf,mv,me,mn⟩)
  · have sb : Saved (a+5+sequenceLength W d f (volume I sel) e N)
        (Slice W B C ps sel start N f (a+5)) w := by
      rw [Nat.add_assoc]
      exact fun v hv => (s v hv).2
    have hs : Slice W B C ps sel start N f 0 (Flat.atBase 5 m) := by
      unfold Slice at sb ⊢
      apply Saved.extractSequence W sb
      intro i hi
      exact (hm (5+i) (Nat.add_lt_add_left hi 5)).trans (congrArg w (Nat.add_assoc a 5 i).symm)
    simpa only [Nat.zero_add] using hs
/-- A copied image supplies all tick records, as well as the shared bank. -/
theorem Layout.pages {a : ℕ} (h : Layout W B C ps sel start N f a m) :
    W.Pages 0 (denseK d (volume I sel)) (Flat.atBase (a+5) m) ∧
    ∀ i<N, TickList B (fun j => C (sel j).val)
      (fun j => Sync.pieceSchedule ps (sel j).val (start+i)) f
      (tickAt W d f (volume I sel) e 0 i) (Flat.atBase (a+5) m) := h.2

/-- The numerical network read from a copied image is the specified product,
with the stated gate count, for either orientation. -/
theorem Layout.read (h : Layout W B C ps sel start N f 0 m)
    (hk : start+N≤ps.length) (ha : 0≤α) (u L : ℕ) (hl : 2≤L)
    (he : e≤2^(7*L^3)) (hn : N≤L^u) (rev : Bool) :
    let P := readAs rev b W.factor W.degree m
      (show m 2=volume I sel from h.1.2.2.1) (show m 3=e from h.1.2.2.2.1)
    (∀ (v : Tensor.VDense.Selected I axes × Fin e → ZMod b) (x : Tensor.VDense.Selected I axes × Fin e),
      P.run (v ∘ (inputCode C sel e).symm) (inputCode C sel e x) =
        (sliceMatrix B ps axes start N rev).mulVec v x) ∧
    (P.size : ℝ) ≤ (volume I sel : ℝ)*e*((d:ℝ)+1)^α*(L:ℝ)^(denseTickExponent u W.factor) := by
  dsimp only
  rw [readAs_eq, h.1.1, h.1.2.1, h.1.2.2.2.2]
  exact ⟨h.2.correct hk rev,h.2.gates rev ha u L hl he hn⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
