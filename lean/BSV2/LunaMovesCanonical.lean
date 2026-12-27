import BSV2.LunaMovesDigits

/-! A local test for the canonical, sorted and padded change list. -/
namespace BSV2.SparseCount
open Finset
variable {G b : ℕ}

def CodeOrdered (c : Code G b) : Prop :=
  ∀ p q : Fin b, ∀ i : Fin G, p < q → c q = some i →
    ∃ i' : Fin G, c p = some i' ∧ i' < i

instance (c : Code G b) : Decidable (CodeOrdered c) := by
  unfold CodeOrdered
  infer_instance

theorem encode_ordered (S : Finset (Fin G)) : CodeOrdered (encode b S) := by
  intro p q i hp hq
  have hq' : (S.sort (· ≤ ·))[q.val]? = some i := hq
  obtain ⟨hqL, hqE⟩ := List.getElem?_eq_some_iff.mp hq'
  have hpL : p.val < (S.sort (· ≤ ·)).length := lt_trans hp hqL
  refine ⟨(S.sort (· ≤ ·))[p.val], ?_, ?_⟩
  · exact List.getElem?_eq_getElem hpL
  · rw [← hqE]
    exact S.sortedLT_sort.getElem_lt_getElem_of_lt hp

theorem codeSet_encode_subset (S : Finset (Fin G)) :
    codeSet (encode b S) ⊆ S := by
  intro i hi
  obtain ⟨_, j, hj⟩ := mem_filter.mp hi
  exact (mem_sort (· ≤ ·)).mp (List.mem_iff_getElem?.mpr ⟨j.val, hj⟩)

theorem encode_codeSet_of_ordered (c : Code G b) (h : CodeOrdered c) :
    encode b (codeSet c) = c := by
  induction b with
  | zero =>
    funext j
    exact j.elim0
  | succ b ih =>
    let d : Code G b := fun j => c j.succ
    have hd : CodeOrdered d := by
      intro p q i hp hq
      exact h p.succ q.succ i (Fin.succ_lt_succ_iff.mpr hp) hq
    cases hc : c 0 with
    | none =>
      have hcn : ∀ j, c j = none := by
        intro j
        induction j using Fin.cases with
        | zero => exact hc
        | succ j =>
          cases he : c j.succ with
          | none => rfl
          | some i =>
            obtain ⟨i', hi', _⟩ := h 0 j.succ i (Fin.succ_pos _) he
            rw [hc] at hi'
            cases hi'
      have hs : codeSet c = ∅ := by
        ext i
        simp [codeSet, hcn]
      funext j
      simp [encode, hs, hcn j]
    | some i =>
      have hds : ∀ k ∈ codeSet d, i < k := by
        intro k hk
        obtain ⟨_, j, hj⟩ := mem_filter.mp hk
        obtain ⟨i', hi', hil⟩ := h 0 j.succ k (Fin.succ_pos _) hj
        rw [hc] at hi'
        cases Option.some.inj hi'
        exact hil
      have hi : i ∉ codeSet d := fun hi => (lt_irrefl i) (hds i hi)
      have hs : codeSet c = insert i (codeSet d) := by
        ext k
        simp only [codeSet, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨j, hj⟩
          induction j using Fin.cases with
          | zero => exact Or.inl (Option.some.inj (hc.symm.trans hj)).symm
          | succ j => exact Or.inr ⟨j, hj⟩
        · rintro (hki | ⟨j, hj⟩)
          · subst k
            exact ⟨0, hc⟩
          · exact ⟨j.succ, hj⟩
      have he := ih d hd
      funext j
      induction j using Fin.cases with
      | zero =>
        simp [encode, hs, sort_insert (· ≤ ·) (fun k hk => (hds k hk).le) hi, hc]
      | succ j =>
        simpa [encode, hs, sort_insert (· ≤ ·) (fun k hk => (hds k hk).le) hi, d] using
          congrFun he j

theorem encode_codeSet_eq_iff (c : Code G b) :
    encode b (codeSet c) = c ↔ CodeOrdered c := by
  constructor
  · intro h
    rw [← h]
    exact encode_ordered _
  · exact encode_codeSet_of_ordered c

variable {I : Fin G → Type} [∀ i, DecidableEq (I i)]

def SelectedChanges (P : Layer I) (x : Address I) (c : Code G b) : Prop :=
  ∀ j i, c j = some i → P.move i (x i) ≠ x i

instance (P : Layer I) (x : Address I) (c : Code G b) :
    Decidable (SelectedChanges P x c) := by
  unfold SelectedChanges
  infer_instance

theorem mem_changes_next {P : Layer I} {x : Address I} {c : Code G b}
    (hs : P.shear = true) (i : Fin G) :
    i ∈ changes x (next P x c) ↔
      i ∈ codeSet c ∧ P.move i (x i) ≠ x i := by
  by_cases hi : i ∈ codeSet c
  · simp [changes, next, hs, hi]
  · simp [changes, next, hs, hi]

theorem changes_next_eq_iff {P : Layer I} {x : Address I} {c : Code G b}
    (hs : P.shear = true) :
    changes x (next P x c) = codeSet c ↔ SelectedChanges P x c := by
  constructor
  · intro h j i hj
    have hi : i ∈ codeSet c := mem_filter.mpr ⟨mem_univ _, j, hj⟩
    exact ((mem_changes_next hs i).mp (h.symm ▸ hi)).2
  · intro h
    ext i
    rw [mem_changes_next hs]
    constructor
    · exact And.left
    · intro hi
      obtain ⟨_, j, hj⟩ := mem_filter.mp hi
      exact ⟨hi, h j i hj⟩

theorem canonical_shear_eq_iff {P : Layer I} {x : Address I} {c : Code G b}
    (hs : P.shear = true) :
    canonical P b x (next P x c) = c ↔
      CodeOrdered c ∧ SelectedChanges P x c := by
  simp only [canonical, hs, ↓reduceIte]
  constructor
  · intro h
    constructor
    · rw [← h]
      exact encode_ordered _
    · intro j i hj
      have hi : i ∈ codeSet c := mem_filter.mpr ⟨mem_univ _, j, hj⟩
      rw [← h] at hi
      have hi' := codeSet_encode_subset _ hi
      exact ((mem_changes_next hs i).mp hi').2
  · rintro ⟨ho, hc⟩
    rw [(changes_next_eq_iff hs).mpr hc]
    exact encode_codeSet_of_ordered c ho

theorem mem_choices_local_iff {P : Layer I} {x : Address I} {c : Code G b} :
    c ∈ choices P b x ↔ P.good b x (next P x c) ∧
      (if P.shear then CodeOrdered c ∧ SelectedChanges P x c else ∀ j, c j = none) := by
  rw [mem_choices]
  cases hs : P.shear with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, canonical, hs]
    constructor
    · rintro ⟨hg, he⟩
      exact ⟨hg, fun j => (congrFun he j).symm⟩
    · rintro ⟨hg, he⟩
      exact ⟨hg, funext fun j => (he j).symm⟩
  | true =>
    simp only [↓reduceIte, canonical_shear_eq_iff hs]

end BSV2.SparseCount

