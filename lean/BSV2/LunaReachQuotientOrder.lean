import BSV2.RAMLayout

/-! The permutation from the physical quotient slots to increasing order. -/
namespace BSV2.RAM

def sortedSlot (n i : ℕ) : ℕ :=
  if n.sqrt < i then n.sqrt + slots n + 1 - i else i

theorem slots_lower (n : ℕ) : 2 * n.sqrt - 1 ≤ slots n := by
  have hs := Nat.sqrt_le n
  have hd : n.sqrt - 1 ≤ n / (n.sqrt + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n.sqrt + 1)).mpr
    by_cases h : n.sqrt = 0
    · simp [h]
    · have he : n.sqrt - 1 + 1 = n.sqrt := by omega
      nlinarith
  unfold slots
  omega

theorem sortedSlot_mem (hi : i ∈ initial (slots n)) :
    sortedSlot n i ∈ initial (slots n) := by
  obtain ⟨hp, hl⟩ := mem_initial.mp hi
  unfold sortedSlot
  split
  · apply mem_initial.mpr
    omega
  · exact hi

theorem sortedSlot_involutive (hi : i ∈ initial (slots n)) :
    sortedSlot n (sortedSlot n i) = i := by
  obtain ⟨hp, hl⟩ := mem_initial.mp hi
  by_cases h : n.sqrt < i
  · have he : sortedSlot n i = n.sqrt + slots n + 1 - i := by
      simp [sortedSlot, h]
    rw [he]
    simp only [sortedSlot, ite_eq_left (show n.sqrt < n.sqrt + slots n + 1 - i by omega)]
    omega
  · simp [sortedSlot, h]

def sortedSlotPerm (n : ℕ) : Equiv.Perm {i : ℕ // i ∈ initial (slots n)} where
  toFun i := ⟨sortedSlot n i, sortedSlot_mem i.property⟩
  invFun i := ⟨sortedSlot n i, sortedSlot_mem i.property⟩
  left_inv i := Subtype.ext (sortedSlot_involutive i.property)
  right_inv i := Subtype.ext (sortedSlot_involutive i.property)

theorem sortedSlot_image (n : ℕ) :
    (initial (slots n)).image (sortedSlot n) = initial (slots n) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact sortedSlot_mem hj
  · intro hi
    exact Finset.mem_image.mpr ⟨sortedSlot n i, sortedSlot_mem hi, sortedSlot_involutive hi⟩

theorem entry_sorted_large (hi : i ∈ initial (slots n)) (h : n.sqrt < i) :
    entry n (sortedSlot n i) = n / (slots n + 1 - i) := by
  have hl := (mem_initial.mp hi).2
  have hs : n.sqrt < n.sqrt + slots n + 1 - i := by omega
  simp only [sortedSlot, ite_eq_left h, entry, ite_eq_left hs]
  rw [show n.sqrt + slots n + 1 - i - n.sqrt = slots n + 1 - i by omega]

private theorem div_small_strict (ha : a ∈ initial n.sqrt) (hb : b ∈ initial n.sqrt)
    (hab : a < b) : n / b < n / a := by
  have hle : n / b ≤ n / a := Nat.div_le_div_left hab.le (mem_initial.mp ha).1
  apply lt_of_le_of_ne hle
  intro he
  have he' := congrArg (n / ·) he
  rw [dual_involutive (small_mem hb), dual_involutive (small_mem ha)] at he'
  omega

theorem entry_sorted_lt (hi : i ∈ initial (slots n)) (hj : j ∈ initial (slots n))
    (hij : i < j) : entry n (sortedSlot n i) < entry n (sortedSlot n j) := by
  by_cases hj' : j ≤ n.sqrt
  · have hi' : i ≤ n.sqrt := by omega
    simpa only [sortedSlot, entry, ite_eq_right (Nat.not_lt.mpr hi'),
      ite_eq_right (Nat.not_lt.mpr hj')] using hij
  by_cases hi' : i ≤ n.sqrt
  · have he : entry n (sortedSlot n i) = i := by simp [sortedSlot, entry, Nat.not_lt.mpr hi']
    have hs := sortedSlot_mem hj
    have hs' : n.sqrt < sortedSlot n j := by
      simp only [sortedSlot, ite_eq_left (show n.sqrt < j by omega)]
      have hl := (mem_initial.mp hj).2
      omega
    rw [he]
    simpa only [entry, ite_eq_left hs'] using hi'.trans_lt (entry_big hs hs').2
  · rw [entry_sorted_large hi (by omega), entry_sorted_large hj (by omega)]
    have hl := (mem_initial.mp hi).2
    have hr := (mem_initial.mp hj).2
    have hb := slots_le n
    apply div_small_strict
    · apply mem_initial.mpr
      omega
    · apply mem_initial.mpr
      omega
    · omega

theorem entry_sorted_strictMonoOn (n : ℕ) :
    StrictMonoOn (fun i => entry n (sortedSlot n i))
      (↑(initial (slots n)) : Set ℕ) := by
  intro i hi j hj hij
  exact entry_sorted_lt hi hj hij

end BSV2.RAM
