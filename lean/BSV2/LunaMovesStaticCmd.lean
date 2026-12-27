import BSV2.LunaMovesStaticRegs

/-! A command reads only its statically bounded initial register prefix. -/
namespace BSV2.RAM
namespace Cmd

def regCount : Cmd → ℕ
  | .skip => 0
  | .store a b => max a.regCount b.regCount
  | .seq a b => max a.regCount b.regCount
  | .branch a b c => max a.regCount (max b.regCount c.regCount)
  | .save a b => max a.regCount (b.regCount-1)
  | .repeatN a b => max a.regCount (b.regCount-1)

theorem eval_regAgree (c : Cmd) (m s t : Mem) (h : RegAgree c.regCount s t) :
    eval m s c = eval m t c := by
  induction c generalizing m s t with
  | skip => rfl
  | store a b =>
    have ha := a.eval_regAgree m s t (h.mono (le_max_left ..))
    have hb := b.eval_regAgree m s t (h.mono (le_max_right ..))
    simp only [eval,ha,hb]
  | seq a b ia ib =>
    have ha := ia m s t (h.mono (le_max_left ..))
    have hb (v : Mem) := ib v s t (h.mono (le_max_right ..))
    simp only [eval,ha,hb]
  | branch a b c ib ic =>
    have ha := a.eval_regAgree m s t (h.mono (le_max_left ..))
    have hb := ib m s t (h.mono ((le_max_left ..).trans (le_max_right ..)))
    have hc := ic m s t (h.mono ((le_max_right ..).trans (le_max_right ..)))
    simp only [eval,ha,hb,hc]
  | save a b ib =>
    have ha := a.eval_regAgree m s t (h.mono (le_max_left ..))
    have hb (v : ℕ) := ib m (BSV2.RAM.push s v) (BSV2.RAM.push t v)
      ((h.push v).mono (show b.regCount ≤ (save a b).regCount+1 by
        simp only [regCount]; omega))
    simp only [eval,ha,hb]
  | repeatN a b ib =>
    have ha := a.eval_regAgree m s t (h.mono (le_max_left ..))
    have hb (v : Mem) (i : ℕ) := ib v (BSV2.RAM.push s i) (BSV2.RAM.push t i)
      ((h.push i).mono (show b.regCount ≤ (repeatN a b).regCount+1 by
        simp only [regCount]; omega))
    simp only [eval,ha,hb]

end Cmd
end BSV2.RAM

