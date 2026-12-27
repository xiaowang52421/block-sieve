import BSV2.MeterMain

/-! A successful finite-machine execution changes at most one memory cell per step. -/
namespace BSV2.RAM.Machine

private theorem set_mem_eq {M R : ℕ} {w v : Data M R} {d x : ℕ}
    (h : w.set d x = some v) : v.mem = w.mem := by
  unfold Data.set at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem wordAct_write {bits R pc j : ℕ} {w v : Data (2^bits) R}
    {op : Instr} (h : wordAct pc w op = some (j,v)) :
    ∃ a : Fin (2^bits), ∀ i : Fin (2^bits), i ≠ a → w.mem i = v.mem i := by
  cases op with
  | lit d x =>
    cases hs : w.set d x with
    | none => simp [wordAct, Instr.act, hs] at h
    | some u =>
      simp [wordAct, Instr.act, hs] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨0, fun i _ => (congrFun (set_mem_eq hs) i).symm⟩
  | mov d a =>
    cases hr : w.read a with
    | none => simp [wordAct, Instr.act, hr] at h
    | some x =>
      cases hs : w.set d x.val with
      | none => simp [wordAct, Instr.act, hr, hs] at h
      | some u =>
        simp [wordAct, Instr.act, hr, hs] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨0, fun i _ => (congrFun (set_mem_eq hs) i).symm⟩
  | load d a =>
    cases hr : w.read a with
    | none => simp [wordAct, Instr.act, hr] at h
    | some x =>
      cases hs : w.set d (w.mem x).val with
      | none => simp [wordAct, Instr.act, hr, hs] at h
      | some u =>
        simp [wordAct, Instr.act, hr, hs] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨0, fun i _ => (congrFun (set_mem_eq hs) i).symm⟩
  | store a b =>
    cases ha : w.read a with
    | none => simp [wordAct, Instr.act, ha] at h
    | some x =>
      cases hb : w.read b with
      | none => simp [wordAct, Instr.act, ha, hb] at h
      | some y =>
        simp [wordAct, Instr.act, ha, hb] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨x, fun i hi => by simp [Data.put, Function.update_of_ne hi]⟩
  | op d o a b =>
    cases ha : w.read a with
    | none => simp [wordAct, ha] at h
    | some x =>
      cases hb : w.read b with
      | none => simp [wordAct, ha, hb] at h
      | some y =>
        by_cases hl : o.legal y.val = true
        · cases hs : w.set d (wordOp o ⟨x⟩ ⟨y⟩).toNat with
          | none => simp [wordAct, ha, hb, hl, hs] at h
          | some u =>
            simp [wordAct, ha, hb, hl, hs] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨0, fun i _ => (congrFun (set_mem_eq hs) i).symm⟩
        · simp [wordAct, ha, hb, hl] at h
  | bz t target =>
    cases hr : w.read t with
    | none => simp [wordAct, Instr.act, hr] at h
    | some x =>
      simp [wordAct, Instr.act, hr] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨0, fun _ _ => rfl⟩
  | jump target =>
    simp [wordAct, Instr.act] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨0, fun _ _ => rfl⟩


private theorem wordNext_write {bits R : ℕ} {P : List Instr}
    {u v : State P (2^bits) R} (h : wordNext P u = some v) :
    ∃ a : Fin (2^bits), ∀ i : Fin (2^bits), i ≠ a → u.2.mem i = v.2.mem i := by
  unfold wordNext at h
  cases hi : P[u.1.val]? with
  | none => simp [hi] at h
  | some op =>
    cases ha : wordAct u.1.val u.2 op with
    | none => simp [hi, ha] at h
    | some z =>
      obtain ⟨j,w⟩ := z
      by_cases hj : j ≤ P.length
      · simp [hi, ha, hj] at h
        subst v
        exact wordAct_write ha
      · simp [hi, ha, hj] at h

private theorem wordRun_write {bits R : ℕ} {P : List Instr} {a : ℕ}
    {u v : State P (2^bits) R} (h : wordRun P a u = some v) :
    ∃ A : Finset ℕ, A.card ≤ a ∧
      ∀ i : Fin (2^bits), u.2.mem i ≠ v.2.mem i → i.val ∈ A := by
  induction a generalizing u with
  | zero =>
    simp only [wordRun, Option.some.injEq] at h
    subst v
    exact ⟨∅, by simp, fun _ hi => (hi rfl).elim⟩
  | succ a ih =>
    cases hn : wordNext P u with
    | none => simp [wordRun, hn] at h
    | some u' =>
      have ht : wordRun P a u' = some v := by simpa [wordRun, hn] using h
      obtain ⟨l,hl⟩ := wordNext_write hn
      obtain ⟨A,hA,hmem⟩ := ih ht
      refine ⟨insert l.val A, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hA)
      · intro i hi
        by_cases he : i = l
        · subst i
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hmem i (fun hv => hi ((hl i he).trans hv)))

theorem Stops.write_bound {bits R a : ℕ} {P : List Instr}
    {w v : Data (2^bits) R} (h : Stops P w v a) :
    ∃ A : Finset ℕ, A.card ≤ a ∧
      ∀ i : Fin (2^bits), w.mem i ≠ v.mem i → i.val ∈ A := by
  unfold Stops at h
  rw [wordArrayRun_eq] at h
  exact wordRun_write h
end BSV2.RAM.Machine

