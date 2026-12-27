import BSV2.LunaScaleVDenseLedgerBlocks

/-! Decode inverse routes and block indices from the physical ledger columns. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView

open Tensor SparseCount
noncomputable section

private theorem find_exact {A : Type} (xs : List A) (p : A → Bool) {a : A}
    (ha : a ∈ xs) (hp : p a = true)
    (hu : ∀ b ∈ xs, p b = true → b = a) : xs.find? p = some a := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons b xs ih =>
    by_cases hb : p b = true
    · have he : b = a := hu b (by simp) hb
      subst b
      simp [List.find?, hp]
    · have hab : a ≠ b := fun he => hb (he ▸ hp)
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hab
      have hu' : ∀ c ∈ xs, p c = true → c = a :=
        fun c hc => hu c (List.mem_cons_of_mem _ hc)
      simpa [List.find?, hb] using ih ha' hp hu'

def inputAt (V : ℕ) (m : RAM.Mem) (o r : ℕ) : Option (Fin V) :=
  (List.finRange V).find? (fun i => decide (routeWord m o i.val = r))

def blockAt (N : ℕ) (m : RAM.Mem) (o r : ℕ) : Option ℕ :=
  (List.range (m (o+2))).find? (fun j => decide
    (m (offsetAt o N + j) ≤ r ∧ r < m (offsetAt o N + j) + 2^(m (widthAt o N + j))))

variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)] {D : Layout I} {m : RAM.Mem} {o : ℕ}

theorem inputAt_route (h : Ledger D m o) (i : Fin D.V) :
    inputAt D.V m o (routeWord m o i.val) = some i := by
  unfold inputAt
  apply find_exact
  · simp
  · simp
  · intro j _ hj
    apply (route_bijective h).1
    apply Fin.ext
    exact of_decide_eq_true hj

theorem blockAt_route (h : Ledger D m o) (p : Blocks D) :
    blockAt (total I) m o (routeWord m o (D.index (blockSite D p)).val) = some p.1.val := by
  classical
  let r := routeWord m o (D.index (blockSite D p)).val
  have hr : r = D.offset (nodeAt D p.1).val + p.2.val := by
    dsimp only [r]
    rw [blockSite_route h p, offsetWord_eq h p.1]
  have hp : p.2.val < 2 ^ dim D.pairs (nodeAt D p.1).val := p.2.isLt
  change blockAt (total I) m o r = some p.1.val
  unfold blockAt
  apply find_exact
  · apply List.mem_range.mpr
    simpa only [h.blocks] using p.1.isLt
  · apply decide_eq_true
    change offsetWord D m o (total I) p.1.val ≤ r ∧
      r < offsetWord D m o (total I) p.1.val + 2^(dimWord D m o (total I) p.1.val)
    rw [offsetWord_eq h p.1, dimWord_eq h p.1]
    omega
  · intro j hj hjr
    have hj' : j < D.M := by simpa only [h.blocks] using (List.mem_range.mp hj)
    let q : Fin D.M := ⟨j,hj'⟩
    have hq := of_decide_eq_true hjr
    change offsetWord D m o (total I) q.val ≤ r ∧
      r < offsetWord D m o (total I) q.val + 2^(dimWord D m o (total I) q.val) at hq
    rw [offsetWord_eq h q, dimWord_eq h q] at hq
    have hn : nodeAt D q = nodeAt D p.1 := by
      by_contra hn
      rcases D.separated (nodeAt D q) (nodeAt D p.1) hn with he|he
      · change D.offset (nodeAt D q).val + 2 ^ dim D.pairs (nodeAt D q).val ≤
          D.offset (nodeAt D p.1).val at he
        omega
      · change D.offset (nodeAt D p.1).val + 2 ^ dim D.pairs (nodeAt D p.1).val ≤
          D.offset (nodeAt D q).val at he
        omega
    have he : q = p.1 := (serial_nodeAt D q).symm.trans
      ((congrArg D.serial hn).trans (serial_nodeAt D p.1))
    exact congrArg Fin.val he

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
