import BSV2.LunaMovesFiniteResult

/-! The finite output prefix is independent of scratch cells, initial
registers and the values of the tables away from the quotient set. -/
namespace BSV2.RAM
open FiniteWords
variable {b n K : ℕ} {T : ℕ → ℕ} {p : Cmd}
variable {F G F' G' : ℕ → ZMod b}
variable {w w' : WordMemory n K} {v v' : WordRegisters n K p}
variable {tr tr' : Trace (WordMemory n K)}

theorem wordResult_agree (hf : OnTable n F F') (hg : OnTable n G G')
    (h : WordResult T p n K F G w v tr)
    (h' : WordResult T p n K F' G' w' v' tr') :
    ∀ q ∈ quotients n, liftMem tr.out (cell 2 (key n q)) =
      liftMem tr'.out (cell 2 (key n q)) := by
  intro q hq
  exact (h.2.2.2.2 q hq).trans
    ((congrArg ZMod.val (tableConvolution_agree hf hg hq)).trans (h'.2.2.2.2 q hq).symm)

theorem tablesWithin_completions (h : TablesWithin b K T p) (hK : 3 ≤ K)
    (hf : OnTable n F F') (hg : OnTable n G G')
    (hw : Inputs n F G (liftMem w)) (hw' : Inputs n F' G' (liftMem w')) :
    ∃ tr tr', WordResult T p n K F G w v tr ∧ WordResult T p n K F' G' w' v' tr' ∧
      ∀ q ∈ quotients n, liftMem tr.out (cell 2 (key n q)) =
        liftMem tr'.out (cell 2 (key n q)) := by
  obtain ⟨tr,htr⟩ := tablesWithin_word_run h hK n F G w v hw
  obtain ⟨tr',htr'⟩ := tablesWithin_word_run h hK n F' G' w' v' hw'
  exact ⟨tr,tr',htr,htr',wordResult_agree hf hg htr htr'⟩

end BSV2.RAM
