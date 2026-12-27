import BSV2.LunaSectionNetSelected

/-! Run the selected writer in the original scope. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Gen.Emit.Bank RAM SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l : ℕ} {z : ZMod b} {A : Type} {Γ : Scope A}
  {m d n k F t : A → ℕ} {J : ∀ x, Fin (m x) → Type}
  [∀ x i, Fintype (J x i)] [∀ x i, DecidableEq (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (m x))}
  {sel : ∀ x, Fin (d x) ≃ ↥(axes x)}
  {α : ℝ}

theorem selected_run [Fact (1<b)] (W : UniformShear b α)
    (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (w : LocalTables h E ps)
    (cs : SelectsAxes Γ d m (fun x i => (sel x i).val))
    (cd : Calc Γ d) (sd : Short Γ.toFrame d)
    (cn : Calc Γ n) (sn : Short Γ.toFrame n) (ck : Calc Γ k)
    (hk : ∀ x, k x+n x ≤ (ps x).length)
    (ha : ∀ x i, 0 < Fintype.card (J x i))
    (hw : Wide Γ.toFrame (fun x => Fintype.card (Address (J x))))
    (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x i, Fintype.card (J x i) ≤ F x)
    (ht : Read Γ t) (he : ∀ x, Γ.free x≤t x) :
    ∃ (q : Cmd) (r : ℕ), ∀ x, ∃ mem,
      Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^r)
        (Fintype.card (Address (fun i => J x (sel x i).val))*Γ.control x^r) mem q ∧
      Kept (Γ.mem x) (t x) mem ∧
      Saved (t x+sequenceLength W (d x) (F x)
        (Fintype.card (Address (fun i => J x (sel x i).val))) (Q x).natDegree (n x))
        (Sequence W (E.basis x) (fun i => U x (sel x i).val)
          (fun i a => Sync.pieceSchedule (ps x) (sel x i).val (k x+a)) (n x) (F x) (t x)) mem :=
  Task.uniform (Writer.start (selected_writer W hl hz w cs cd sd cn sn ck hk ha hw cf sf hf) ht he)

end BSV2.RAM.Gen.ListedGrid