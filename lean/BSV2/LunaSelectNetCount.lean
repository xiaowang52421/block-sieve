import BSV2.LunaScaleVDenseLedgerBlocks
import BSV2.LunaSpaceVDenseGlobal
import BSV2.LunaSpaceVDenseDecode
import BSV2.LunaRateVDenseHeaders

/-! Count the gates in the physical pages selected by a ledger. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Bank
noncomputable section
variable {b G K t o : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [NeZero b]
  {D : Layout I} {m : Mem} {α : ℝ} (U : UniformShear b α)

def bankCount (b v K N : ℕ) (m : Mem) (t o : ℕ) (j : Fin (m (o+2))) : ℕ :=
  let k := m (widthAt o N+j.val)
  let a := Bank.address t v K k
  (Bank.unpack b m a (m (a+span v k)) k).count

theorem ledger_bankCount (h : Ledger D m o) (hp : U.Pages t K m)
    (hw : ∀ z : D.Node, dim D.pairs z.val ≤ K) :
    (∑ j : Fin (m (o+2)), bankCount b U.factor K (total I) m t o j) =
      (Listed.globalTable D.pairs (tagAt D) U.table).count := by
  let e : Fin (m (o+2)) ≃ Fin D.M := finCongr h.blocks
  rw [Listed.globalTable_count]
  calc
    _ = ∑ j : Fin (m (o+2)), (U.table (dim D.pairs (tagAt D (e j)))).count := by
      apply Finset.sum_congr rfl
      intro j _
      have he := dimWord_eq h (e j)
      change m (widthAt o (total I)+j.val) = dim D.pairs (tagAt D (e j)) at he
      unfold bankCount
      rw [he]
      exact (hp _ (hw (nodeAt D (e j)))).count
    _ = _ := Equiv.sum_comp e (fun j => (U.table (dim D.pairs (tagAt D j))).count)

theorem full_width_le (C : Radix.Letters I) (Q : Pairs I) (j : Fin (Layout.full C Q).M) :
    dim Q (tagAt (Layout.full C Q) j) ≤ denseK G (total I) := by
  let D := Layout.full C Q
  have he : D.V = total I := Finset.card_univ
  rw [← he]
  exact layout_width_le D (J:=Finset.univ)
    (fun i hi => (hi (Finset.mem_univ i)).elim) (by simp) (nodeAt D j)

theorem full_ledger_bankCount (C : Radix.Letters I) (Q : Pairs I)
    (h : Ledger (Layout.full C Q) m o) (hp : U.Pages t (denseK G (total I)) m) :
    (∑ j : Fin (m (o+2)), bankCount b U.factor (denseK G (total I)) (total I) m t o j) =
      (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count :=
  ledger_bankCount U h hp (fun z => by
    change dim Q z.val ≤ denseK G (total I)
    simpa only [tagAt,nodeAt_serial] using full_width_le C Q ((Layout.full C Q).serial z))

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView



