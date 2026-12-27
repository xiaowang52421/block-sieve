import BSV2.LunaMovesTables
import BSV2.LunaMovesFinite

/-! Enlarging the word size preserves the program and its time bound. The
larger fixed constant accommodates the complete interleaved table layout. -/
namespace BSV2.RAM
open FiniteWords
variable {b c c' n : ℕ} {T : ℕ → ℕ} {p : Cmd}

theorem wordBits_mono (n : ℕ) (h : c ≤ c') : wordBits n c ≤ wordBits n c' :=
  Nat.mul_le_mul_left _ h

theorem correctWithin_word_mono (h : CorrectWithin b c T p) (hc : c ≤ c') :
    CorrectWithin b c' T p := by
  refine ⟨h.1.trans_le hc,?_⟩
  intro n f g m s hi
  obtain ⟨w,hw,ho⟩ := h.2 n f g m s hi
  refine ⟨w,⟨hw.1,hw.2.1,hw.2.2.1.trans ?_,hw.2.2.2⟩,ho⟩
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) (wordBits_mono n hc)) 1

theorem tablesWithin_word_mono (h : TablesWithin b c T p) (hc : c ≤ c') :
    TablesWithin b c' T p :=
  correctWithin_iff_tablesWithin.mp
    (correctWithin_word_mono (correctWithin_iff_tablesWithin.mpr h) hc)

theorem cell_lt_word (n K : ℕ) (hK : 3 ≤ K) {ch q : ℕ}
    (hc : ch < 3) (hq : q ∈ quotients n) :
    cell ch (key n q) < 2^wordBits n K := by
  have hk := (mem_initial.mp (key_mem hq)).2
  have hs := slots_le n
  have hn := Nat.sqrt_le_self n
  have hcell : cell ch (key n q) ≤ 6*n+2 := by unfold cell; omega
  have hp : 6*n+2 < (n+2)^3 := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  exact (hcell.trans_lt hp).trans_le
    ((Nat.pow_le_pow_right (by omega : 0 < n+2) hK).trans (word_fits n (by omega)).le)

theorem modulus_lt_word (n K b : ℕ) (hb : b ≤ K) : b < 2^wordBits n K := by
  have hbits : K ≤ wordBits n K := by
    unfold wordBits
    have : 0 < Nat.log 2 (n+2)+1 := by omega
    nlinarith
  exact (hb.trans hbits).trans_lt Nat.lt_two_pow_self

/-- Every pair of quotient tables has a finite encoding in the enlarged
word memory. The extra cells can contain zero. -/
theorem finite_inputs_exist [NeZero b] (n K : ℕ) (hK : 3 ≤ K) (hb : b ≤ K)
    (F G : ℕ → ZMod b) :
    ∃ w : WMem (2^wordBits n K), Inputs n F G (liftMem w) := by
  let m := init n F G (fun _ => 0)
  have hm : ∀ a, m a < 2^wordBits n K := by
    intro a
    unfold m init
    split
    · exact (ZMod.val_lt _).trans (modulus_lt_word n K b hb)
    · split
      · exact (ZMod.val_lt _).trans (modulus_lt_word n K b hb)
      · positivity
  refine ⟨projectMem m,?_,?_⟩
  · intro q hq
    rw [lift_project_at m (cell_lt_word n K hK (by decide : 0 < 3) hq) (hm _)]
    exact (init_ok n F G (fun _ => 0)).1 q hq
  · intro q hq
    rw [lift_project_at m (cell_lt_word n K hK (by decide : 1 < 3) hq) (hm _)]
    exact (init_ok n F G (fun _ => 0)).2 q hq

end BSV2.RAM

