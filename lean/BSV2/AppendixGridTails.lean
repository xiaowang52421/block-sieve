import BSV2.AppendixGridLetters

/-! The second walk scatters one record for every matched row.
Sync.Match.once supplies exactly the no-collision condition. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N : ℕ} {m s w : Mem}
variable {A : Type} [Fintype A] [DecidableEq A] {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

def remote := op .add (reg 3) (op .mul (lit 3) (op .sub source (lit 1)))
def tailCode := Cmd.branch source
  (.call [remote,reg 0,lit 1,lit 1] triple) .skip
def fillTails := Cmd.repeatN (reg 0) tailCode

omit [Fintype A] [DecidableEq A] in
theorem tailCode_none (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B)
    (hn : M.get x = none) :
    Cmd.Runs m (push (nameRegs s N r t) (C x).val) B 36 m tailCode := by
  have h := source_ok s hx x hr ht
  simp only [encoded,hn] at h
  exact (Cmd.no_ok h _ (Cube.skip_ok m _ _)).mono (by decide)

theorem tailCode_some (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B)
    (hn : M.get x = some y) :
    ∃ w, Cmd.Runs m (push (nameRegs s N r t) (C x).val) B 36 w tailCode ∧
      Keeps (t+3*(C y).val) 3 m w ∧ Name C M w t y := by
  let u := push (nameRegs s N r t) (C x).val
  have hi := (C x).isLt
  have hj := (C y).isLt
  have hs := source_ok s hx x hr ht
  simp only [encoded,hn] at hs
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=(C x).val) rfl (show (C x).val ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have h₁ := lit_ok m u (show 1 ≤ B by omega)
  have hv := sub_ok hs h₁
  rw [Nat.add_sub_cancel] at hv
  have ha := add_ok h₃ (mul_ok (lit_ok _ _ (show 3 ≤ B by omega)) hv (by omega)) (by omega)
  obtain ⟨w,hw,hk,he⟩ := call_triple ha (by omega) h₀ h₁ h₁
  refine ⟨w,Cmd.yes_ok hs (Nat.succ_ne_zero _) hw _,hk,fun f => ?_⟩
  rw [secondary_label C hn f]
  exact he.atField f

structure Placed (C : A ≃ Fin N) (M : Sync.Match A) (m : Mem)
    (t i : ℕ) (w : Mem) : Prop where
  keeps : Keeps t (3*N) m w
  heads : ∀ x, primary M x → Name C M w t x
  tails : ∀ x y, (C x).val < i → M.get x = some y → Name C M w t y

theorem Placed.step (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B)
    (hw : Placed C M m t (C x).val w) :
    ∃ w', Cmd.Runs w (push (nameRegs s N r t) (C x).val) B 36 w' tailCode ∧
      Placed C M m t ((C x).val+1) w' := by
  have hw' := hx.transfer (w:=w) (fun i hi => hw.keeps i (Or.inl (hi.trans_le hr)))
  cases hn : M.get x with
  | none =>
    refine ⟨w,tailCode_none s hw' hr ht hn,hw.keeps,hw.heads,fun z y hz hy => ?_⟩
    have h : (C z).val ≠ (C x).val := by
      intro e
      obtain rfl := C.injective (Fin.ext e)
      rw [hn] at hy
      contradiction
    exact hw.tails z y (by omega) hy
  | some y =>
    obtain ⟨w',hr',hk,hv⟩ := tailCode_some s hw' hr ht hn
    have hi := (C y).isLt
    refine ⟨w',hr',⟨fun i hi' => ?_,fun z hp => ?_,fun z y' hz hy => ?_⟩⟩
    · rw [hk _ (by omega),hw.keeps _ hi']
    · exact (hw.heads z hp).transfer hk (fun h => hp x (by rw [h];exact hn))
    rcases eq_or_ne y' y with h|h
    · exact h.symm ▸ hv
    have hne : (C z).val ≠ (C x).val := by
      intro e
      obtain rfl := C.injective (Fin.ext e)
      exact h (Option.some.inj (hy.symm.trans hn))
    exact (hw.tails z y' (by omega) hy).transfer hk h

theorem fillTails_ok (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B)
    (h₀ : ∀ x, primary M x → Name C M m t x) :
    ∃ w, Cmd.Runs m (nameRegs s N r t) B (3+N*39) w fillTails ∧
      Keeps t (3*N) m w ∧ Named C M w t := by
  let u := nameRegs s N r t
  let Inv := Placed C M m t
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,h₀,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have step (i : ℕ) (hi : i<N) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 36 w' tailCode ∧ Inv (i+1) w' := by
    obtain ⟨x,hx'⟩ := C.surjective ⟨i,hi⟩
    have : (C x).val=i := congrArg Fin.val hx'
    subst i
    exact hw.step s hx hr ht
  have hn := Expr.slot_ok m 0 (s:=u) (x:=N) rfl (show N ≤ B by omega)
  obtain ⟨w,hw,hv⟩ := Cmd.repeat_const hn Inv init step
  refine ⟨w,hw.mono (by omega),hv.keeps,fun x => ?_⟩
  by_cases he : primary M x
  · exact hv.heads _ he
  unfold primary at he
  push Not at he
  obtain ⟨z,hz⟩ := he
  exact hv.tails z x (C z).isLt hz

def nameAxis := Cmd.seq fillHeads fillTails

theorem nameAxis_ok (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B) :
    ∃ w, Cmd.Runs m (nameRegs s N r t) B (6+N*72) w nameAxis ∧
      Keeps t (3*N) m w ∧ Named C M w t := by
  obtain ⟨v,hv,hk,hh⟩ := fillHeads_ok s hx hr ht
  have hy := hx.transfer (w:=v) (fun i hi => hk i (Or.inl (hi.trans_le hr)))
  obtain ⟨w,hw,ht',hh'⟩ := fillTails_ok s hy hr ht hh
  exact ⟨w,(Cmd.seq_ok hv hw).mono (by omega),hk.trans ht',hh'⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
