import BSV2.LunaRateDenseStorageLayout
import BSV2.ListedGridPaper

/-! The actual generator writes a header, a shared bank, and the tick pages.
The specification keeps the saved prefix, which is stronger than its decoded
network semantics and also applies to every copied representation. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.Appendix.Gen.Emit BSV2.Appendix.Gen.Emit.Grid BSV2.Appendix.Gen.Emit.Bank
open BSV2.Appendix.Product.Tape.Fixed BSV2.RAM SparseCount Tensor
open Polynomial AdjoinRoot

noncomputable section

set_option maxHeartbeats 800000

variable {b l : ℕ} {z : ZMod b} {A : Type} {Γ : Scope A}
  {m d n k t : A → ℕ} {J : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (m x))}
  {sel : ∀ x, Fin (d x) ≃ ↥(axes x)} {α : ℝ}

/-- A single command writes the complete saved representation. The initial
memory is arbitrary within `Γ`; the command preserves its first `t x` words. -/
theorem builds_layout [Fact (1<b)] (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (v : LocalTables h E ps)
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val))
    (cd : Calc Γ d) (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x≤(ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) :
    ∃ (F : A → ℕ), Calc Γ F ∧ Short Γ.toFrame F ∧
      (∀ x i, Fintype.card (J x i) ≤ F x) ∧ ∃ (q : Cmd) (r : ℕ), ∀ x, ∃ w,
      Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^r)
        (volume (J x) (sel x)*Γ.control x^r) w q ∧
      Kept (Γ.mem x) (t x) w ∧
      5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x)
        ≤ volume (J x) (sel x)*Γ.control x^r ∧
      Saved (t x+(5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
          (Q x).natDegree (n x)))
        (fun w => Header (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x) (t x) w ∧
          Slice W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) (t x+5) w) w := by
  obtain ⟨F,cf,sf,hf⟩ := h.maxArity
  have hv := selected_volume_pos (d:=d) ha (fun x i => (sel x i).val)
  have cv := selected_calc h sel cs cd ha hw
  have sd := selected_count h sel
  have go := Writer.start (Writer.append (header_writer hv cd cf cv E.degree cn)
    (selected_writer (sel:=sel) W hl hz v cs cd sd cn sn ck hk ha hw cf sf hf) hv (.const 5)) ht he
  obtain ⟨q,r,hq⟩ := Task.uniform go
  have hb : Budget Γ.toFrame (fun x => volume (J x) (sel x))
      (fun x => 5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x)) :=
    (Budget.short (.const 5) hv).add (sequenceLength_budget W sd sf E.small sn hv)
  obtain ⟨a,⟨s,hs⟩,hL⟩ := hb
  refine ⟨F,cf,sf,hf,q,max r s,fun x => ?_⟩
  obtain ⟨w,hr,hkeep,hsave⟩ := hq x
  have hc := (hs x).trans (Γ.control.mono x (le_max_right r s))
  have hm := Γ.words.mono x (le_max_left r s)
  exact ⟨w,(raisePeak hr hm).mono (Nat.mul_le_mul_left _
      (Γ.control.mono x (le_max_left r s))),hkeep,(hL x).trans
      (Nat.mul_le_mul_left _ hc),hsave⟩

/-- The same statement for the prime-power shear used in the dense theorem. -/
theorem dense_prime_power_layout {p ν : ℕ} [Fact (1 < p^(ν+1))]
    (hp : p.Prime) (hα : 1/2 < α) :
    ∃ W : UniformShear (p^(ν+1)) α,
      ∀ {A : Type} {Γ : Scope A} {m d n k t : A → ℕ}
      {J : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
      {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
      {Q : A → (ZMod (p^(ν+1)))[X]} {E : Ext Γ Q}
      {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
      {axes : ∀ x, Finset (Fin (m x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)},
      LocalTables h E ps → SelectsAxes Γ d m (fun x i => (sel x i).val) →
      Calc Γ d → Calc Γ n → Short Γ.toFrame n → Calc Γ k →
      (∀ x, k x+n x≤(ps x).length) → (∀ x i, 0 < Fintype.card (J x i)) →
      Wide Γ.toFrame (fun x => Fintype.card (Address (J x))) →
      Read Γ t → (∀ x, Γ.free x≤t x) →
      ∃ (F : A → ℕ), Calc Γ F ∧ Short Γ.toFrame F ∧
      (∀ x i, Fintype.card (J x i) ≤ F x) ∧ ∃ (q : Cmd) (r : ℕ), ∀ x, ∃ w,
        Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^r)
          (volume (J x) (sel x)*Γ.control x^r) w q ∧
        Kept (Γ.mem x) (t x) w ∧
        5+sequenceLength W (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x)
          ≤ volume (J x) (sel x)*Γ.control x^r ∧
        Saved (t x+(5+sequenceLength W (d x) (F x) (volume (J x) (sel x))
            (Q x).natDegree (n x)))
          (fun w => Header (d x) (F x) (volume (J x) (sel x)) (Q x).natDegree (n x) (t x) w ∧
            Slice W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) (F x) (t x+5) w) w := by
  obtain ⟨W⟩ := Bank.shear_primePower hp ν hα
  obtain ⟨z,hz⟩ := (Cost.radix_unit ν hp).exists_right_inv
  exact ⟨W,fun v cs cd cn sn ck hk ha hw ht he =>
    builds_layout W (Cost.radix_choice p) ((mul_comm _ _).trans hz)
      v cs cd cn sn ck hk ha hw ht he⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
