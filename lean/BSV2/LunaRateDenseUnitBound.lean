import BSV2.LunaRateDenseUnitCore

/-! A uniform bound on the original representation can be supplied before
compilation. Enlarging the physical width then supplies an initial state. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.RAM BSV2.RAM.Machine BSV2.RAM.Machine.UnitStep

noncomputable section

theorem fits_mono {n d K R : ℕ} {m s : Mem} (hd : d ≤ K)
    (h : FitsInput n d R m s) : FitsInput n K R m s := by
  have hb : wordSize n d ≤ wordSize n K :=
    Nat.pow_le_pow_right (by decide) (wordBits_mono n hd)
  refine ⟨?_,?_,fun i hi => (h.2.2 i hi).trans_le hb⟩
  · intro i hi
    by_cases hj : i < wordSize n d
    · exact (h.1 i hj).trans_le hb
    · rw [h.2.1 i (by omega)]
      exact pow_pos (by decide) _
  · intro i hi
    exact h.2.1 i (hb.trans hi)

/-- The initial representation bound `d` is fixed before compiling the
program. This guarantees physical initial states for all inputs fitting `d`. -/
theorem physical_command_at (q : Cmd) (c d : ℕ) :
    ∃ K R, max (max c d) 5 ≤ K ∧ Fixed K R (compile q) ∧
      ∀ (n t : ℕ) (m s out : Mem), FitsInput n d R m s →
        Cmd.Runs m s (wordSize n c-1) t out q → PhysicalRun q n K R (160*t) m s out := by
  obtain ⟨K,R,hK,hf,_⟩ := BSV2.RAM.Machine.UnitStep.with_buffer q (max (max c d) 5)
  have hc : max c 5 ≤ K := (max_le
    ((le_max_left c d).trans (le_max_left ..)) (le_max_right ..)).trans hK
  have hd : d ≤ K := ((le_max_right c d).trans (le_max_left ..)).trans hK
  exact ⟨K,R,hK,hf,fun n t m s out hi hr => physical_run hc hf (fits_mono hd hi) hr⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
