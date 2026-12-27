import BSV2.LunaSelectLowerCmdRepeat

/-! A fixed command is lowered using only the expression compiler's contract. -/
namespace BSV2.RAM.Lower

theorem cmdCode_ok (he : ExprRuns) (c : Cmd) : CmdSpec c := by
  induction c with
  | skip => exact cmdSkip
  | store a v => exact cmdStore he a v
  | seq a b ha hb => exact cmdSeq ha hb
  | branch a b c hb hc => exact cmdBranch he hb hc a
  | save a b hb => exact cmdSave he hb a
  | repeatN a b hb => exact cmdRepeat he hb a

/-- The source prefix is placed in the initial fixed register file. -/
theorem cmdCode_runs (he : ExprRuns) (a : Cmd) (m s : Mem) {B t : ℕ} {w : Mem}
    (hB : 1 ≤ B) (h : Cmd.Runs m s B t w a) :
    ∃ u, Exec (cmdCode a id a.regCount) ⟨m,s⟩ u ∧ u.out.mem = w ∧
      (∀ i < a.regCount, u.out.regs i = s i) ∧
      u.ticks ≤ 20*t ∧ u.peak ≤ B ∧ u.valid = true := by
  have ha : Agree a.regCount id s ⟨m,s⟩ := fun _ _ => rfl
  have hd : Below a.regCount id a.regCount := fun _ hi => hi
  obtain ⟨u,hu,hs⟩ := cmdCode_ok he a ha hd
  refine ⟨u,hu,?_,hs.keep,?_,?_,?_⟩
  · exact hs.mem.trans h.1
  · exact hs.ticks.trans (Nat.mul_le_mul_left _ h.2.1)
  · exact hs.peak.trans (max_le hB h.2.2.1)
  · exact hs.valid.trans h.2.2.2

end BSV2.RAM.Lower
