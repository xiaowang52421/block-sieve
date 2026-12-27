import BSV2.UnitStepSubroutine

/-! A valid low-level run leaves the entire lifted memory equal to the specified output. This includes the zero extension above the last machine address. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {s out : Mem} {q : Cmd} {w : Data (2^bits) R}

theorem execute_memory (hw : 5 < 2^bits) (hr : slots (compile q) ≤ R)
    (hs : ∀ i : Fin R, (w.regs i).val = s i.val)
    (h : Cmd.Runs (liftMem w.mem) s (2^bits-1) t out q) :
    ∃ a ≤ 160*t, ∃ v, StopsAfter (compile q) w v a ∧
      liftMem v.mem = out ∧
      ∀ a' v', StopsAfter (compile q) w v' a' → a'=a ∧ v'=v := by
  have hv : Models ⟨liftMem w.mem,s⟩ w := ⟨liftMem_at _,fun i => (hs i).symm⟩
  obtain ⟨a,ha,v,ht,ho,hu⟩ := execute hw hr hv h
  refine ⟨a,ha,v,ht,?_,hu⟩
  funext i
  by_cases hi : i < 2^bits
  · exact (liftMem_at v.mem ⟨i,hi⟩).trans (ho ⟨i,hi⟩).symm
  · have he := (runs_heap (fun z _ => liftMem_bound w.mem z) h).2 i (by omega)
    rw [he,liftMem,dite_eq_right hi,liftMem,dite_eq_right hi]

def Initial (xs : List ℕ) (w : Data (2^bits) R) :=
  liftMem w.mem = 0 ∧ Loaded xs w ∧ ∀ i : Fin R, (w.regs i).val = frame 0 xs i.val

theorem initial_exists (hR : xs.length ≤ R) (hw : ∀ x ∈ xs, x < 2^bits) :
    ∃ w : Data (2^bits) R, Initial xs w := by
  have hf (i : Fin R) : frame 0 xs i.val < 2^bits := by
    by_cases hi : i.val < xs.length
    · rw [frame_read _ _ _ hi]
      exact hw _ (List.getElem_mem hi)
    · have h := frame_get (0 : Mem) xs (i.val-xs.length)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h]
      exact Nat.two_pow_pos _
  refine ⟨⟨fun _ => ⟨0,Nat.two_pow_pos _⟩,fun i => ⟨_,hf i⟩⟩,?_,
    ⟨hR,fun i hi => frame_read _ _ _ hi⟩,fun _ => rfl⟩
  funext i
  simp [liftMem]

end BSV2.RAM.Machine.UnitStep
