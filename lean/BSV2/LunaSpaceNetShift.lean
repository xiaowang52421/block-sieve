import BSV2.LunaSpaceNetShiftRow

/-! Extract a sequence as a standalone object at address zero. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Product.Tape.Fixed BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid
open BSV2.Appendix.Gen.Emit.Bank SparseCount Tensor
noncomputable section
variable {b G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] {K : Type} [CommRing K] [Algebra (ZMod b) K]
  {B : PowerVec (ZMod b) K e} {C : Radix.Letters I} {T : ∀ i, Sync.Tick K (I i)}
  {a c F : ℕ} {w : Mem}

theorem tickList_shift (h : TickList B C T F (a+c) w) :
    TickList B C T F c (Flat.atBase a w) := by
  have hd : densePos (a+c) G F (total I) = a+densePos c G F (total I) := by
    simp only [densePos,DenseLedger.ledgerAt,DenseLedger.maskAt,DenseLedger.gateAt,Nat.add_assoc]
  have h₁ := h.1
  have h₂ := h.2
  rw [hd] at h₁
  rw [Nat.add_assoc] at h₂
  exact ⟨ledger_shift h₁,monoList_shift h₂⟩

theorem Sequence.shift {α : ℝ} [Fact (1<b)] (W : UniformShear b α)
    {n : ℕ} {S : ∀ i, ℕ → Sync.Tick K (I i)} (h : Sequence W B C S n F (a+c) w) :
    Sequence W B C S n F c (Flat.atBase a w) := by
  refine ⟨pages_shift W h.1,fun i hi => ?_⟩
  have ht : tickAt W G F (total I) e (a+c) i = a+tickAt W G F (total I) e c i := by
    simp only [tickAt,Nat.add_assoc]
  have hh := h.2 i hi
  rw [ht] at hh
  exact tickList_shift hh

theorem Saved.extractSequence {α : ℝ} [Fact (1<b)] (W : UniformShear b α)
    {n : ℕ} {S : ∀ i, ℕ → Sync.Tick K (I i)} {m : Mem}
    (s : Saved (a+sequenceLength W G F (total I) e n) (Sequence W B C S n F a) w)
    (hm : ∀ i < sequenceLength W G F (total I) e n, m i=w (a+i)) :
    Sequence W B C S n F 0 m := by
  let w' : Mem := fun i => if i<a then w i else m (i-a)
  have hw' : ∀ i < a+sequenceLength W G F (total I) e n, w' i=w i := by
    intro i hi
    by_cases hia : i<a
    · simp only [w',hia,ite_true]
    · have hh : i-a < sequenceLength W G F (total I) e n := by omega
      simp only [w',hia,ite_false]
      rw [hm _ hh,show a+(i-a)=i by omega]
  have hs := s w' hw'
  have he : Flat.atBase a w' = m := by
    funext i
    simp only [Flat.atBase,w',show ¬ a+i<a by omega,ite_false,Nat.add_sub_cancel_left]
  rw [← he]
  exact Sequence.shift W (a:=a) (c:=0) hs

end
end BSV2.RAM.Gen.ListedGrid
