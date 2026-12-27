import BSV2.LunaReachAscendingBase
import BSV2.LunaMovesFiniteResult
import BSV2.MachineRegisters

/-! Realize both sorted input regions in finite memory, with a zero output region. -/
namespace BSV2.RAM.Ascending
open FiniteWords
variable {b n K R : ℕ}

def initialMem (n : ℕ) (F G : ℕ → ZMod b) : Mem := fun a =>
  if a < base n then 0
  else if a < base n + slots n then
    (F (entry n (sortedSlot n (a - base n + 1)))).val
  else if a < base n + slots n + slots n then
    (G (entry n (sortedSlot n (a - (base n + slots n) + 1)))).val
  else 0

theorem initialMem_first (F G : ℕ → ZMod b) (hi : i ∈ initial (slots n)) :
    initialMem n F G (addr n 0 i) = (F (entry n (sortedSlot n i))).val := by
  obtain ⟨hp,hl⟩ := mem_initial.mp hi
  have ha : addr n 0 i = base n + (i-1) := by simp [addr]
  rw [ha]
  simp only [initialMem, ite_eq_right (show ¬ base n + (i-1) < base n by omega),
    ite_eq_left (show base n + (i-1) < base n + slots n by omega),
    show base n + (i-1) - base n + 1 = i by omega]

theorem initialMem_second (F G : ℕ → ZMod b) (hi : i ∈ initial (slots n)) :
    initialMem n F G (addr n 1 i) = (G (entry n (sortedSlot n i))).val := by
  obtain ⟨hp,hl⟩ := mem_initial.mp hi
  have ha : addr n 1 i = base n + slots n + (i-1) := by simp [addr]
  rw [ha]
  simp only [initialMem, ite_eq_right (show ¬ base n + slots n + (i-1) < base n by omega),
    ite_eq_right (show ¬ base n + slots n + (i-1) < base n + slots n by omega),
    ite_eq_left (show base n + slots n + (i-1) < base n + slots n + slots n by omega),
    show base n + slots n + (i-1) - (base n + slots n) + 1 = i by omega]

theorem initialMem_output (F G : ℕ → ZMod b) (hi : i ∈ initial (slots n)) :
    initialMem n F G (addr n 2 i) = 0 := by
  have hp := (mem_initial.mp hi).1
  have ha : addr n 2 i = base n + slots n + slots n + (i-1) := by
    unfold addr
    omega
  rw [ha]
  simp only [initialMem, ite_eq_right (show ¬ base n + slots n + slots n + (i-1) < base n by omega),
    ite_eq_right (show ¬ base n + slots n + slots n + (i-1) < base n + slots n by omega),
    ite_eq_right (show ¬ base n + slots n + slots n + (i-1) < base n + slots n + slots n by omega)]

theorem initialMem_lt [NeZero b] (F G : ℕ → ZMod b) (hb : b < wordSize n K) (a : ℕ) :
    initialMem n F G a < wordSize n K := by
  have hM : 0 < wordSize n K := by unfold wordSize; positivity
  unfold initialMem
  split
  · exact hM
  · split
    · exact (ZMod.val_lt _).trans hb
    · split
      · exact (ZMod.val_lt _).trans hb
      · exact hM

theorem initial_zero_exists [NeZero b] (hk : 6 ≤ K) (hb : b < wordSize n K) (hr : 0 < R)
    (F G : ℕ → ZMod b) :
    ∃ w : Machine.Data (wordSize n K) R, Machine.Loaded [n] w ∧
      HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem) ∧
      ∀ i ∈ initial (slots n), liftMem w.mem (addr n 2 i) = 0 := by
  let : NeZero (wordSize n K) := ⟨by unfold wordSize; positivity⟩
  have haddr {ch i : ℕ} (hc : ch < 3) (hi : i ∈ initial (slots n)) :
      addr n ch i < wordSize n K :=
    (addr_lt hc hi).trans_le
      ((Nat.pow_le_pow_right (by omega : 0 < n+2) hk).trans (word_fits n (by omega)).le)
  have hn : ∀ x ∈ [n], x < wordSize n K := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact input_lt_word n K (by omega)
  obtain ⟨w,hw,hl⟩ := Machine.load_exists
    (projectMem (M:=wordSize n K) (initialMem n F G)) (NeZero.pos _)
    (show [n].length ≤ R by simpa using (Nat.succ_le_of_lt hr)) hn
  have he {ch i : ℕ} (hc : ch < 3) (hi : i ∈ initial (slots n)) :
      liftMem w.mem (addr n ch i) = initialMem n F G (addr n ch i) := by
    rw [hw]
    exact lift_project_at _ (haddr hc hi) (initialMem_lt F G hb _)
  exact ⟨w,hl,fun i hi => (he (by decide) hi).trans (initialMem_first F G hi),
    fun i hi => (he (by decide) hi).trans (initialMem_second F G hi),
    fun i hi => (he (by decide) hi).trans (initialMem_output F G hi)⟩

theorem initial_exists [NeZero b] (hk : 6 ≤ K) (hb : b < wordSize n K) (hr : 0 < R)
    (F G : ℕ → ZMod b) :
    ∃ w : Machine.Data (wordSize n K) R, Machine.Loaded [n] w ∧
      HoldsSorted n 0 F (liftMem w.mem) ∧ HoldsSorted n 1 G (liftMem w.mem) := by
  obtain ⟨w,hw,hf,hg,_⟩ := initial_zero_exists hk hb hr F G
  exact ⟨w,hw,hf,hg⟩

end BSV2.RAM.Ascending
