import BSV2.ListedGridImage
import BSV2.LunaScaleNetHeader
import BSV2.LunaSpaceNetShift

/-! Every exact copy of the emitted interval has the same semantics and gate bound. No ambient memory is needed. -/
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

theorem saved_output (hk : start+N≤ps.length) (ha : 0≤α) (u L : ℕ)
    (hl : 2≤L) (he : e ≤ 2^(7*L^3)) (hn : N≤L^u)
    (s : Saved (a+(5+sequenceLength W d f (volume I sel) e N))
      (fun m => Header d f (volume I sel) e N a m ∧ Slice W B C ps sel start N f (a+5) m) w) :
    Output W B C ps sel start N u L a (5+sequenceLength W d f (volume I sel) e N) w := by
  intro m hm
  obtain ⟨hd,hf,hv,he',hn'⟩ := s.self.1
  have md : m 0=d := (hm 0 (by omega)).trans hd
  have mf : m 1=f := (hm 1 (by omega)).trans hf
  have mv : m 2=volume I sel := (hm 2 (by omega)).trans hv
  have me : m 3=e := (hm 3 (by omega)).trans he'
  have mn : m 4=N := (hm 4 (by omega)).trans hn'
  have sb : Saved (a+5+sequenceLength W d f (volume I sel) e N)
      (Slice W B C ps sel start N f (a+5)) w := by
    rw [Nat.add_assoc]
    exact fun v hv' => (s v hv').2
  have hs : Slice W B C ps sel start N f 0 (Flat.atBase 5 m) := by
    unfold Slice at sb ⊢
    apply Saved.extractSequence W sb
    intro i hi
    exact (hm (5+i) (Nat.add_lt_add_left hi 5)).trans (congrArg w (Nat.add_assoc a 5 i).symm)
  refine ⟨?_,mv,me,fun rev => ?_⟩
  · unfold imageLength
    rw [md,mf,mv,me,mn]
    rfl
  · dsimp only
    rw [readAs_eq,md,mf,mn]
    exact ⟨hs.correct hk rev,hs.gates rev ha u L hl he hn⟩

end

end BSV2.RAM.Gen.ListedGrid
