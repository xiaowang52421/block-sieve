import BSV2.UnitStepExact

/-! A general compiler bound for standalone subroutines with arbitrary register contents and scratch memory. The specification relates every machine address to the source memory. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {m s out : Mem} {q : Cmd} {w : Data (2^bits) R}

theorem execute (hw : 5 < 2^bits) (hr : slots (compile q) ≤ R)
    (hs : Models ⟨m,s⟩ w) (h : Cmd.Runs m s (2^bits-1) t out q) :
    ∃ a ≤ 160*t, ∃ v, StopsAfter (compile q) w v a ∧
      (∀ i : Fin (2^bits), out i.val = (v.mem i).val) ∧
      ∀ a' v', StopsAfter (compile q) w v' a' → a'=a ∧ v'=v := by
  obtain ⟨v,⟨u,hu,hv⟩,he⟩ := compile_ok q (by omega : 1 < 2^bits) hr hs h
  have hr' : Stops (compile q) w v u :=
    (wordRuns_stop_unique_of_run (code:=(compile q).toArray) (by simp) hv).2.1
  obtain ⟨a,ha,_,hb⟩ := hr'.measured
  have hc := measured_stop hw ha
  exact ⟨a,by omega,v,hc,he,fun _ _ h' => hc.unique h'⟩

theorem static (c : ℕ) (P : List Instr) :
    let K := Machine.width 0 c P
    5 ≤ K ∧ c ≤ K ∧ Fixed K (slots P+2) P := by
  have hk : 5 ≤ Machine.width 0 c P := by unfold Machine.width; omega
  refine ⟨hk,by unfold Machine.width; omega,⟨⟨fits_width 0 c P (Nat.le_add_right ..) le_rfl,
    fun n => word_bits_bounds n (by omega)⟩,fun n o => ?_⟩⟩
  exact macro_fits o (modulus_lt_word n _ 5 hk)

end BSV2.RAM.Machine.UnitStep
