import BSV2.AppendixGridLedger
import BSV2.AppendixGridRoute

/-! Read the indexed layout from the persistent ledger. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView

open Finset Tensor SparseCount
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] {D : Layout I} {m : RAM.Mem} {o : ℕ}

noncomputable section

private theorem count_equiv {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}
    (e : A ≃ Fin N) (x : A) :
    Prefix.count univ (fun y => (e y).val) (e x).val = (e x).val := by
  have hc : (Prefix.earlier univ (fun y => (e y).val) (e x).val).card =
      (range (e x).val).card := by
    apply Finset.card_bij (fun y _ => (e y).val)
    · intro y hy
      exact mem_range.mpr (mem_filter.mp hy).2
    · intro y _ z _ he
      exact e.injective (Fin.ext he)
    · intro j hj
      have hj' := mem_range.mp hj
      refine ⟨e.symm ⟨j, hj'.trans (e x).isLt⟩,?_,by simp⟩
      exact mem_filter.mpr ⟨mem_univ _,by simpa using hj'⟩
  exact hc.trans (card_range _)

/-- In the full layout, the compressed site rank is the original radix code. -/
theorem full_index (C : Radix.Letters I) (Q : Pairs I) (x : (Layout.full C Q).Site) :
    ((Layout.full C Q).index x).val = (Radix.code C x.val).val :=
  count_equiv (Radix.code C) x.val

def nodeAt (D : Layout I) (j : Fin D.M) : D.Node :=
  (Equiv.ofBijective D.serial D.serial_bijective).symm j

theorem serial_nodeAt (D : Layout I) (j : Fin D.M) : D.serial (nodeAt D j) = j :=
  (Equiv.ofBijective D.serial D.serial_bijective).apply_symm_apply j

theorem nodeAt_serial (D : Layout I) (z : D.Node) : nodeAt D (D.serial z) = z :=
  (Equiv.ofBijective D.serial D.serial_bijective).symm_apply_apply z

def dimWord (_D : Layout I) (m : RAM.Mem) (o N j : ℕ) := m (widthAt o N+j)
def offsetWord (_D : Layout I) (m : RAM.Mem) (o N j : ℕ) := m (offsetAt o N+j)
def routeWord (m : RAM.Mem) (o j : ℕ) := m (routeAt o+j)

theorem dimWord_eq (h : Ledger D m o) (j : Fin D.M) :
    dimWord D m o (total I) j.val = dim D.pairs (nodeAt D j).val := by
  have he := h.width (nodeAt D j)
  rw [serial_nodeAt] at he
  exact he

theorem offsetWord_eq (h : Ledger D m o) (j : Fin D.M) :
    offsetWord D m o (total I) j.val = D.offset (nodeAt D j).val := by
  have he := h.offset (nodeAt D j)
  rw [serial_nodeAt] at he
  exact he

theorem routeWord_eq (h : Ledger D m o) (x : D.Site) :
    routeWord m o (D.index x).val = (D.pack x).val := h.route x

theorem routeWord_offset (h : Ledger D m o) (x : D.Site) :
    routeWord m o (D.index x).val =
      offsetWord D m o (total I) (D.serial (D.node x)).val + D.inside x.val := by
  rw [routeWord_eq h,offsetWord_eq h,nodeAt_serial]
  rfl

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
