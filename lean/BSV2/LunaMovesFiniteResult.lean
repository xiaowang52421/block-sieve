import BSV2.LunaMovesFiniteLayout

/-! Transfer the full quotient-table contract to the checked finite word
machine. Initial scratch cells and initial register words are arbitrary. -/
namespace BSV2.RAM
open FiniteWords
variable {b c K : ℕ} {T : ℕ → ℕ} {p : Cmd}

abbrev wordSize (n K : ℕ) := 2^wordBits n K
abbrev WordMemory (n K : ℕ) := WMem (wordSize n K)
abbrev WordRegisters (n K : ℕ) (p : Cmd) := WRegs (wordSize n K) p

theorem input_lt_word (n K : ℕ) (hK : 0 < K) : n < wordSize n K := by
  have hp : n+2 ≤ (n+2)^K := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+2) hK
  exact (show n < n+2 by omega).trans_le (hp.trans (word_fits n hK).le)

theorem liftRegs_bound {M : ℕ} [NeZero M] {q : Cmd} (v : WRegs M q) (i : ℕ) :
    liftRegs v i < M := by
  unfold liftRegs
  split
  · exact (v _).isLt
  · exact NeZero.pos M

/-- The observable finite execution and its word-RAM certificate. -/
def WordResult (T : ℕ → ℕ) (p : Cmd) (n K : ℕ) (F G : ℕ → ZMod b)
    (w : WordMemory n K) (v : WordRegisters n K p) (tr : Trace (WordMemory n K)) : Prop :=
  runWord p w (projectRegs p (push (liftRegs v) n)) = some tr ∧
    tr.ticks ≤ T n ∧ tr.peak < wordSize n K ∧ tr.valid = true ∧
    Holds n 2 (tableConvolution n F G) (liftMem tr.out)

theorem tablesWithin_word_run (h : TablesWithin b K T p) (hK : 3 ≤ K)
    (n : ℕ) (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K p)
    (hi : Inputs n F G (liftMem w)) :
    ∃ tr, WordResult T p n K F G w v tr := by
  obtain ⟨z,hz,ho⟩ := h.2 n F G (liftMem w) (liftRegs v) hi
  have hn : n < wordSize n K := input_lt_word n K (by omega)
  have hr : ∀ i < p.regCount, push (liftRegs v) n i < wordSize n K := by
    intro i hi
    cases i with
    | zero => exact hn
    | succ i => exact liftRegs_bound v i
  have hp : (Cmd.eval (liftMem w) (push (liftRegs v) n) p).peak < wordSize n K := by
    have hh : (Cmd.eval (liftMem w) (push (liftRegs v) n) p).peak ≤ wordSize n K-1 := hz.2.2.1
    exact hh.trans_lt (Nat.sub_lt (NeZero.pos (wordSize n K)) (by decide))
  obtain ⟨out,hout,hval⟩ := runWord_of_eval p w
    (projectRegs p (push (liftRegs v) n)) (liftMem w) (push (liftRegs v) n)
    (fun _ _ => rfl) (lift_project_regs _ hr) hp hz.2.2.2
  refine ⟨⟨out,(Cmd.eval (liftMem w) (push (liftRegs v) n) p).ticks,
    (Cmd.eval (liftMem w) (push (liftRegs v) n) p).peak,true⟩,?_,hz.2.1,hp,rfl,?_⟩
  · exact hout
  · intro q hq
    let a : Fin (wordSize n K) :=
      ⟨cell 2 (key n q),cell_lt_word n K hK (by decide : 2 < 3) hq⟩
    change liftMem out a.val = _
    rw [liftMem_at]
    exact (hval a).trans ((congrFun hz.1 a.val).trans (ho q hq))

theorem correctWithin_word_run (h : CorrectWithin b c T p) (n : ℕ)
    (F G : ℕ → ZMod b) (w : WordMemory n (c+b+8))
    (v : WordRegisters n (c+b+8) p) (hi : Inputs n F G (liftMem w)) :
    ∃ tr, WordResult T p n (c+b+8) F G w v tr := by
  have ht := correctWithin_iff_tablesWithin.mp h
  exact tablesWithin_word_run (tablesWithin_word_mono ht (by omega : c ≤ c+b+8))
    (by omega) n F G w v hi

/-- All pairs of quotient tables can be encoded and executed at the enlarged
fixed word size, with the original program and time bound. -/
theorem correctWithin_finite [NeZero b] (h : CorrectWithin b c T p) (n : ℕ)
    (F G : ℕ → ZMod b) (v : WordRegisters n (c+b+8) p) :
    ∃ w tr, Inputs n F G (liftMem w) ∧ WordResult T p n (c+b+8) F G w v tr := by
  obtain ⟨w,hw⟩ := finite_inputs_exist n (c+b+8) (by omega) (by omega) F G
  obtain ⟨tr,htr⟩ := correctWithin_word_run h n F G w v hw
  exact ⟨w,tr,hw,htr⟩

theorem tablesWithin_finite [NeZero b] (h : TablesWithin b c T p) (n : ℕ)
    (F G : ℕ → ZMod b) (v : WordRegisters n (c+b+8) p) :
    ∃ w tr, Inputs n F G (liftMem w) ∧ WordResult T p n (c+b+8) F G w v tr :=
  correctWithin_finite (correctWithin_iff_tablesWithin.mpr h) n F G v

end BSV2.RAM

