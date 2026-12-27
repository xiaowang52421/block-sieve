import BSV2.UnitStepBuffers

/-! A successful source run can be executed by the fixed unit-step machine
when its actual initial memory and register prefix fit the finite word model. -/
namespace BSV2.RAM.Gen.ListedGrid.DenseStorage

open BSV2.RAM BSV2.RAM.FiniteWords BSV2.RAM.Machine
open BSV2.RAM.Machine.UnitStep

noncomputable section

/-- Representability of the actual source state, including the zero tail. -/
def FitsInput (n K R : ℕ) (m s : Mem) :=
  (∀ i < wordSize n K, m i < wordSize n K) ∧
  (∀ i, wordSize n K ≤ i → m i = 0) ∧
  (∀ i < R, s i < wordSize n K)

def MatchesInput {n K R : ℕ} (m s : Mem) (w : Data (wordSize n K) R) :=
  liftMem w.mem = m ∧ ∀ i : Fin R, (w.regs i).val = s i.val

/-- The representability conditions are necessary and sufficient. -/
theorem fits_iff {n K R : ℕ} {m s : Mem} :
    FitsInput n K R m s ↔ ∃ w : Data (wordSize n K) R, MatchesInput m s w := by
  constructor
  · rintro ⟨hm,hz,hs⟩
    let w : Data (wordSize n K) R :=
      ⟨fun i => ⟨m i.val,hm i.val i.isLt⟩, fun i => ⟨s i.val,hs i.val i.isLt⟩⟩
    refine ⟨w,?_,fun _ => rfl⟩
    funext i
    by_cases hi : i < wordSize n K
    · exact liftMem_at w.mem ⟨i,hi⟩
    · simpa only [liftMem,hi,dite_false] using (hz i (by omega)).symm
  · rintro ⟨w,hm,hs⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [← hm]
      exact (liftMem_bound w.mem i).trans_lt (Nat.sub_lt (by positivity) (by decide))
    · intro i hi
      rw [← hm,liftMem,dite_eq_right (by omega)]
    · intro i hi
      rw [← hs ⟨i,hi⟩]
      exact (w.regs ⟨i,hi⟩).isLt

/-- Actual unit-step execution, with its unique stopping time and entire memory. -/
def PhysicalRun (q : Cmd) (n K R t : ℕ) (m s out : Mem) :=
  (∃ w : Data (wordSize n K) R, MatchesInput m s w) ∧
  ∀ w : Data (wordSize n K) R, MatchesInput m s w →
    ∃ a ≤ t, ∃ v, StopsAfter (compile q) w v a ∧ liftMem v.mem = out ∧
      ∀ a' v', StopsAfter (compile q) w v' a' → a'=a ∧ v'=v

theorem physical_run {q : Cmd} {n K R c t : ℕ} {m s out : Mem}
    (hc : max c 5 ≤ K) (hf : Fixed K R (compile q))
    (hi : FitsInput n K R m s) (h : Cmd.Runs m s (wordSize n c-1) t out q) :
    PhysicalRun q n K R (160*t) m s out := by
  refine ⟨fits_iff.mp hi,fun w hw => ?_⟩
  have h5 : 5 < 2^wordBits n K := modulus_lt_word n K 5 ((le_max_right c 5).trans hc)
  have hr : BSV2.RAM.Machine.slots (compile q) ≤ R := hf.1.1.1
  have hb : wordSize n c-1 ≤ wordSize n K-1 := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (wordBits_mono n ((le_max_left c 5).trans hc))) _
  have hw' : Cmd.Runs (liftMem w.mem) s (2^wordBits n K-1) t out q := by
    rw [hw.1]
    exact h.expand hb
  exact execute_memory h5 hr hw.2 hw'

/-- Compilation and the enlarged width are fixed before the input and its
source run are supplied. -/
theorem physical_command (q : Cmd) (c : ℕ) :
    ∃ K R, max c 5 ≤ K ∧ Fixed K R (compile q) ∧
      ∀ (n t : ℕ) (m s out : Mem), FitsInput n K R m s →
        Cmd.Runs m s (wordSize n c-1) t out q → PhysicalRun q n K R (160*t) m s out := by
  obtain ⟨K,R,hK,hf,_⟩ := with_buffer q (max c 5)
  exact ⟨K,R,hK,hf,fun n t m s out hi h => physical_run hK hf hi h⟩

end
end BSV2.RAM.Gen.ListedGrid.DenseStorage
