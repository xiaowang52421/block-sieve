import BSV2.LunaRateDenseStorageGenerate

/-! Transfer the generated page layout to the word and time bounds used in the
paper. The transfer preserves the saved prefix and its copy specification. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid BSV2.Appendix.Gen.Emit.Bank
open BSV2.Appendix.Product.Tape.Fixed BSV2.RAM SparseCount Tensor Cost
open Polynomial AdjoinRoot

noncomputable section

variable {b l : ℕ} [Fact (1<b)] {z : ZMod b} {A : Type} {Γ : Scope A}
  {m d n k t s L : A → ℕ} {J : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (m x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)} {α : ℝ}

/-- Paper-scale bounds for the actual writer. A single command works at all
inputs, and the entire written interval can be copied and decoded. -/
theorem builds_paper_layout (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : LocalTables h E ps)
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val))
    (cd : Calc Γ d) (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x≤(ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) (c a : ℕ)
    (hW : ∀ x, Γ.words x ≤ (s x+2)^c)
    (hR : ∀ x, Γ.control x ≤ LocalBase (s x) (Q x).natDegree (L x)^a) :
    ∃ F : A → ℕ, Calc Γ F ∧ Short Γ.toFrame F ∧ (∀ x i, Fintype.card (J x i) ≤ F x) ∧
    ∃ (q : Cmd) (r c' : ℕ), 0<c' ∧ ∀ x, ∃ w,
      Cmd.Runs (Γ.mem x) (Γ.regs x) (2^wordBits (s x) c'-1)
        (volume (J x) (sel x)*LocalBase (s x) (Q x).natDegree (L x)^r) w q ∧
      Kept (Γ.mem x) (t x) w ∧
      5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x)
        ≤ volume (J x) (sel x)*LocalBase (s x) (Q x).natDegree (L x)^r ∧
      Saved (t x+(5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
          (Q x).natDegree (n x)))
        (fun m => Header (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x) (t x) m ∧
          Slice W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) (t x+5) m) w ∧
      (∀ m, (∀ i < 5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
          (Q x).natDegree (n x), m i=w (t x+i)) →
        Layout W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) 0 m) := by
  obtain ⟨F,cf,sf,hf,q,j,hq⟩ := builds_layout W hl hz v cs cd cn sn ck hk ha hw ht he
  refine ⟨F,cf,sf,hf,q,a*j,c*j+1,by omega,fun x => ?_⟩
  obtain ⟨w,hr,hkeep,hlen,hs⟩ := hq x
  have hm : Γ.words x^j ≤ 2^wordBits (s x) (c*j+1)-1 := by
    apply le_trans (Nat.pow_le_pow_left (hW x) j)
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ (c*j))).trans
      (Nat.le_sub_one_of_lt (word_fits _ (by omega)))
  have hb := Nat.mul_le_mul_left (volume (J x) (sel x)) (Nat.pow_le_pow_left (hR x) j)
  rw [← pow_mul] at hb
  exact ⟨w,(raisePeak hr hm).mono hb,hkeep,hlen.trans hb,hs,
    fun m h => copy_layout hs h⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
