import BSV2.LunaEdgesLabelsUnitProgram

/-! A single word size and register bank work for every input and all three
operations. The operation and all of its arguments are ordinary input registers. -/
namespace BSV2.RAM.Lookup.UnitLabels
open Machine Machine.UnitStep FiniteWords

private theorem word_scale (n W : ℕ) : wordSize n W * 8 ≤ wordSize n (W+5) := by
  unfold wordSize wordBits
  rw [show (8:ℕ) = 2^3 by decide, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hp : 0 < Nat.log 2 (n+2)+1 := by omega
  nlinarith

theorem fixed_program : ∃ K R : ℕ, 60 ≤ K ∧ 5 ≤ R ∧ Fixed K R (Machine.compile program) := by
  let P := Machine.compile program
  let W := Machine.width 0 60 P
  have hW : 60 ≤ W := by unfold W Machine.width; omega
  have hr : Machine.room P ≤ W := by unfold W Machine.width; omega
  have hm (n : ℕ) : wordSize n W ≤ wordSize n (W+5) :=
    Nat.pow_le_pow_right (by decide) (wordBits_mono n (by omega))
  have hfit : Fits (W+5) (Machine.slots P+5) P := by
    refine ⟨by omega,fun n => ⟨?_,?_,?_⟩⟩
    · have hs := slots_add_lt_word P n W hr
      have hw := word_scale n W
      omega
    · exact (length_lt_word P n W hr).trans_le (hm n)
    · intro a ha x hx
      exact (field_lt_word P n W hr ha hx).trans_le (hm n)
  refine ⟨W+5,Machine.slots P+5,by omega,by omega,?_⟩
  exact ⟨⟨hfit,fun n => word_bits_bounds n (by omega)⟩,
    fun n o => macro_fits o (modulus_lt_word n (W+5) 5 (by omega))⟩
theorem input_registers {n K R mode x S d : ℕ} (hk : 60 ≤ K) (hr : 5 ≤ R)
    (hm : mode ≤ 2) (hx : x ≤ n) (hs : S ≤ n) (hd : d ≤ n+2)
    (mem : WMem (wordSize n K)) :
    ∃ w : Data (wordSize n K) R, w.mem = mem ∧
      ∀ i : Fin R, (w.regs i).val = args mode x S d n i.val := by
  have h₀ : n+2 ≤ (n+2)^60 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<n+2) (by decide : 1 ≤ 60))
  have h₁ : n+2 < wordSize n K :=
    (h₀.trans_lt (word_fits n (by decide : 0<60))).trans_le
      (Nat.pow_le_pow_right (by decide) (wordBits_mono n hk))
  change n+2 < 2^wordBits n K at h₁
  have hh : ∀ y ∈ [mode,x,S,d,n], y < 2^wordBits n K := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨w,hw,hr'⟩ := registers (bits:=wordBits n K) (R:=R) mem [mode,x,S,d,n]
    (by simp; omega) hh
  exact ⟨w,hw,hr'⟩

end BSV2.RAM.Lookup.UnitLabels

