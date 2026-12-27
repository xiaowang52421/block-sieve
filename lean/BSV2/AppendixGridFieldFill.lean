import BSV2.AppendixGridFieldCode

/-! A compact column is written with one conditional store per
original address, including selected singletons and the empty grid.
Untouched memory includes the input tables and all future scratch. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Field
variable {f : Field}

def writeCode (f : Field) := Cmd.repeatN (reg 0) f.step

def writeTime (N : ℕ) := 3 + N*34

theorem step_ok (ws : Workspace D m v c a d B) (s : Mem) (x : Address I)
    (ho : o+total I ≤ a) (hr : f.Ready D m o (D.siteKey x)) :
    ∃ w, Cmd.Runs m (point s v a d o D x) B 31 w f.step ∧ Keeps o (total I) m w ∧
      f.Ready D w o (D.siteKey x+1) := by
  have ht := test_ok ws s o x f
  by_cases h : f.live D x
  · rw [ite_eq_left h] at ht
    have ha := ws.middle
    have hd := ws.high
    have hi := row_lt h
    have he := Expr.slot_ok m 9 (s:=point s v a d o D x) (x:=o) rfl (show o ≤ B by omega)
    have hv := add_ok he (row_ok ws s o x f) (by omega)
    refine ⟨_,Cmd.yes_ok ht (by decide) (Cmd.store_ok hv (data_ok ws s o x h)) _,
      fun j hj => ?_,hr.write h⟩
    rw [RAM.write,ite_eq_right (by omega)]
  · rw [ite_eq_right h] at ht
    exact ⟨m,(Cmd.no_ok ht _ (Cube.skip_ok m _ _)).mono (by decide),Keeps.refl _ _ _,hr.skip h⟩

theorem fill_ok (ws : Workspace D m v c a d B) (f : Field) (s : Mem)
    (hc : c ≤ o) (ho : o+total I ≤ a) :
    ∃ w, Cmd.Runs m (regs s v a d o (total I)) B (writeTime (total I)) w f.writeCode ∧
      Keeps o (total I) m w ∧ f.Ready D w o (total I) := by
  let u := regs s v a d o (total I)
  let Inv := fun r w => Keeps o (total I) m w ∧ f.Ready D w o r
  have hi : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hs (i : ℕ) (hi : i < total I) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 31 w' f.step ∧ Inv (i+1) w' := by
    obtain ⟨x,hx⟩ := D.code.surjective ⟨i,hi⟩
    have he : D.siteKey x = i := congrArg Fin.val hx
    subst i
    obtain ⟨w',h₁,h₂,h₃⟩ := step_ok (ws.frame hw.1 hc ho) s x ho hw.2
    exact ⟨w',h₁,hw.1.trans h₂,h₃⟩
  obtain ⟨w,hw,hk,he⟩ := Cmd.repeat_const
    (Expr.slot_ok m 0 (s:=u) (x:=total I) rfl ws.room) Inv hi hs
  exact ⟨w,hw.mono (by unfold writeTime;omega),hk,he⟩

end Field
end BSV2.Appendix.Gen.Emit.Grid
