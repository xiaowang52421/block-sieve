import BSV2.UnitStepProblem
import BSV2.MeterImpulse

/-! A unit transition can write at most one physical memory address. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits R : ℕ}

private theorem advance_mem {j : ℕ} {v : Data (2^bits) R} {u : Configuration P bits R}
    (h : advance P j v = some u) : u.1.2.mem = v.mem := by
  unfold advance at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem set_mem {w v : Data (2^bits) R} {d x : ℕ}
    (h : w.set d x = some v) : v.mem = w.mem := by
  unfold Data.set at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem arithmetic_mem {w : WordState P bits R} {d : ℕ} {o : Op}
    {x y : Fin (2^bits)} {s : Primitive.State bits} {u : Configuration P bits R}
    (h : arithmetic w d o x y s = some u) : u.1.2.mem = w.2.mem := by
  unfold arithmetic at h
  cases hz : Primitive.arrayStep (code bits o) (BitVec.ofFin x) (BitVec.ofFin y) s with
  | none => simp [hz] at h
  | some z =>
    by_cases he : z.pc.val = (code bits o).size
    · cases hs : w.2.set d z.out.toNat with
      | none => simp [hz, he, hs] at h
      | some v =>
        have ha : advance P (w.1.val+1) v = some u := by simpa [hz, he, hs] using h
        exact (advance_mem ha).trans (set_mem hs)
    · simp [hz, he] at h
      subst u
      rfl

private theorem set_advance_mem {w : Data (2^bits) R} {d x j : ℕ}
    {u : Configuration P bits R}
    (h : (w.set d x).bind (advance P j) = some u) : u.1.2.mem = w.mem := by
  cases hs : w.set d x with
  | none => simp [hs] at h
  | some v =>
    have ha : advance P j v = some u := by simpa [hs] using h
    exact (advance_mem ha).trans (set_mem hs)

private theorem dispatch_write {w : WordState P bits R} {i : Instr} {p : Phase bits}
    {u : Configuration P bits R} (h : dispatch w i p = some u) :
    ∃ a : Fin (2^bits), ∀ j : Fin (2^bits), j ≠ a → w.2.mem j = u.1.2.mem j := by
  cases p with
  | ready =>
    cases i with
    | lit d x =>
      have hm : u.1.2.mem = w.2.mem := set_advance_mem h
      exact ⟨0, fun j _ => (congrFun hm j).symm⟩
    | mov d a =>
      cases hr : w.2.read a with
      | none => simp [dispatch, hr] at h
      | some x =>
        have hh : (w.2.set d x.val).bind (advance P (w.1.val+1)) = some u := by
          simpa [dispatch, hr] using h
        have hm := set_advance_mem hh
        exact ⟨0, fun j _ => (congrFun hm j).symm⟩
    | load d a =>
      cases hr : w.2.read a with
      | none => simp [dispatch, hr] at h
      | some x =>
        have hh : (w.2.set d (w.2.mem x).val).bind (advance P (w.1.val+1)) = some u := by
          simpa [dispatch, hr] using h
        have hm := set_advance_mem hh
        exact ⟨0, fun j _ => (congrFun hm j).symm⟩
    | store a b =>
      cases ha : w.2.read a with
      | none => simp [dispatch, ha] at h
      | some x =>
        cases hb : w.2.read b with
        | none => simp [dispatch, ha, hb] at h
        | some y =>
          have hh : advance P (w.1.val+1) (w.2.put x y) = some u := by
            simpa [dispatch, ha, hb] using h
          refine ⟨x, fun j hj => ?_⟩
          rw [advance_mem hh]
          simp [Data.put, Function.update_of_ne hj]
    | jump j =>
      have hm : u.1.2.mem = w.2.mem := advance_mem h
      exact ⟨0, fun j _ => (congrFun hm j).symm⟩
    | bz a b =>
      cases hr : w.2.read a with
      | none => simp [dispatch, hr] at h
      | some x =>
        simp [dispatch, hr] at h
        subst u
        exact ⟨0, fun _ _ => rfl⟩
    | op d o a b =>
      cases ha : w.2.read a with
      | none => simp [dispatch, ha] at h
      | some x =>
        cases hb : w.2.read b with
        | none => simp [dispatch, ha, hb] at h
        | some y =>
          by_cases ho : o.legal y.val = true
          · have hh : arithmetic w d o x y (first bits) = some u := by
              simpa [dispatch, ha, hb, ho] using h
            have hm := arithmetic_mem hh
            exact ⟨0, fun j _ => (congrFun hm j).symm⟩
          · simp [dispatch, ha, hb, ho] at h
  | tested z =>
    cases i <;> simp [dispatch] at h
    have hm := advance_mem h
    exact ⟨0, fun j _ => (congrFun hm j).symm⟩
  | inside s =>
    cases i <;> simp [dispatch] at h
    case op d o a b =>
      cases ha : w.2.read a with
      | none => simp [ha] at h
      | some x =>
        cases hb : w.2.read b with
        | none => simp [ha, hb] at h
        | some y =>
          have hh : arithmetic w d o x y s = some u := by
            simpa [ha, hb] using h
          have hm := arithmetic_mem hh
          exact ⟨0, fun j _ => (congrFun hm j).symm⟩

theorem step_write {x y : Configuration P bits R} (h : step x = some y) :
    ∃ a : Fin (2^bits), ∀ j : Fin (2^bits), j ≠ a → x.1.2.mem j = y.1.2.mem j := by
  unfold step at h
  cases hf : P.toArray[x.1.1.val]? with
  | none => simp [hf] at h
  | some i =>
    have hh : dispatch x.1 i x.2 = some y := by simpa [hf] using h
    exact dispatch_write hh

theorem run_write_bound {t : ℕ} {x y : Configuration P bits R} (h : run t x = some y) :
    ∃ A : Finset ℕ, A.card ≤ t ∧
      ∀ i : Fin (2^bits), x.1.2.mem i ≠ y.1.2.mem i → i.val ∈ A := by
  induction t generalizing x with
  | zero =>
    simp only [run, Option.some.injEq] at h
    subst y
    exact ⟨∅, by simp, fun _ hi => (hi rfl).elim⟩
  | succ t ih =>
    cases hs : step x with
    | none => simp [run, hs] at h
    | some z =>
      have ht : run t z = some y := by simpa [run, hs] using h
      obtain ⟨a,ha⟩ := step_write hs
      obtain ⟨A,hA,hmem⟩ := ih ht
      refine ⟨insert a.val A, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hA)
      · intro i hi
        by_cases he : i = a
        · subst i
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hmem i (fun hv => hi ((ha i he).trans hv)))

theorem Solves.output_lower {b K : ℕ} (h : Solves b K R P) (hb : 2 ≤ b) (n : ℕ) :
    (quotients n).card ≤ worstTime b K R P n := by
  obtain ⟨⟨w,hl,hf,hg⟩,hr⟩ := (h.2 n).2 (pulse b) (pulse b)
  obtain ⟨t,ht,v,hv,ho,_⟩ := hr (blankOutput w) hl
    ⟨hf.blank (by decide), hg.blank (by decide)⟩
  obtain ⟨A,hA,hm⟩ := run_write_bound hv
  exact (output_changed hb ho A hm).trans (hA.trans ht)

end BSV2.RAM.Machine.UnitStep
