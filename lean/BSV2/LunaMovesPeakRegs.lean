import BSV2.LunaMovesPeakCmd
import BSV2.LunaMovesFinite

/-! A successful bounded trace tolerates arbitrary unread initial registers. -/
namespace BSV2.RAM.FiniteWords
variable {M : ℕ} [NeZero M]

theorem eval_projectRegs_of_peak (q : Cmd) (m s : Mem)
    (hp : (Cmd.eval m s q).peak < M) :
    Cmd.eval m s q = Cmd.eval m (liftRegs (projectRegs (M:=M) q s)) q := by
  let r : Mem := fun i => if i < q.regCount then s i else 0
  have hr : RegAgree q.regCount s r := fun i hi => by simp [r,hi]
  have he := Cmd.eval_regAgree q m s r hr
  have hl : LowRegs (M-1) r (liftRegs (projectRegs (M:=M) q s)) := by
    intro i hi
    by_cases h : i < q.regCount
    · have hs : s i < M := by
        have hi' : s i ≤ M-1 := by simpa only [r,h,ite_true] using hi
        have hm := NeZero.pos M
        omega
      simp only [r,h,ite_true,liftRegs,projectRegs,dite_true,Fin.val_ofNat,Nat.mod_eq_of_lt hs]
    · simp only [r,h,ite_false,liftRegs,dite_false]
  exact he.trans (cmd_low_ext q m r _ hl (by rw [← he]; omega))

theorem runWord_of_peak (q : Cmd) (w : WMem M) (m s : Mem)
    (hm : Agree (M-1) m (liftMem w))
    (hp : (Cmd.eval m s q).peak < M) (hv : (Cmd.eval m s q).valid = true) :
    ∃ out : WMem M,
      runWord q w (projectRegs (M:=M) q s) =
        some ⟨out,(Cmd.eval m s q).ticks,(Cmd.eval m s q).peak,true⟩ ∧
      ∀ a : Fin M, (out a).val = (Cmd.eval m s q).out a.val := by
  let v := projectRegs (M:=M) q s
  have he := eval_projectRegs_of_peak q m s hp
  have hp' : (Cmd.eval m (liftRegs v) q).peak < M := by rw [← he]; exact hp
  have hv' : (Cmd.eval m (liftRegs v) q).valid = true := by rw [← he]; exact hv
  obtain ⟨out,hw,ho⟩ := runWord_of_eval q w v m (liftRegs v) hm
    (fun _ _ => rfl) hp' hv'
  refine ⟨out,?_,?_⟩
  · rw [he]
    exact hw
  · intro a
    rw [he]
    exact ho a

end BSV2.RAM.FiniteWords
