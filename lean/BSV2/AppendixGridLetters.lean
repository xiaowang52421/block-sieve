import BSV2.AppendixGridThree

/-! Compile an axis in two linear walks. First write every tentative
head record. Only non-head records are replaced by the scatter pass.
The source is a flat array of length N. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N : ℕ} {m s w : Mem}
variable {A : Type} [Fintype A] [DecidableEq A] {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

def Read (C : A ≃ Fin N) (M : Sync.Match A) (m : Mem) (r : ℕ) :=
  ∀ x : A, m (r+(C x).val) = encoded C M x

def Name (C : A ≃ Fin N) (M : Sync.Match A) (m : Mem) (t : ℕ) (x : A) :=
  ∀ f : Fin 3, m (t+3*(C x).val+f.val)=token C M.paired x f

def Named (C : A ≃ Fin N) (M : Sync.Match A) (m : Mem) (t : ℕ) :=
  ∀ x : A, Name C M m t x

omit [Fintype A] [DecidableEq A] in
theorem Read.transfer (hx : Read C M m r) (hk : ∀ i < r+N, w i=m i) :
    Read C M w r := fun x => (hk _ (Nat.add_lt_add_left (C x).isLt _)).trans (hx x)

theorem Name.transfer (hx : Name C M m t x) (hk : Keeps (t+3*(C y).val) 3 m w)
    (hne : x≠y) : Name C M w t x := by
  have he : (C x).val ≠ (C y).val := fun h => hne (C.injective (Fin.ext h))
  intro f
  have := f.isLt
  rw [hk _ (by omega)]
  exact hx f

theorem Named.transfer (hx : Named C M m t) (hk : ∀ i < t+3*N, w i=m i) :
    Named C M w t := by
  intro x f
  rw [hk _ (by have := f.isLt;have := (C x).isLt;omega)]
  exact hx x f

def nameRegs (s : Mem) (N r t : ℕ) := frame s [N,r,t]
def dest := op .add (reg 3) (op .mul (lit 3) (reg 0))
def source := indexE 2 (reg 0)
def headCode := Cmd.call [dest,reg 0,branch source (lit 1) (lit 0),lit 0] triple
def fillHeads := Cmd.repeatN (reg 0) headCode

omit [Fintype A] [DecidableEq A] in
theorem source_ok (s : Mem) (hx : Read C M m r) (x : A) (hr : r+N ≤ t) (ht : t+3*N ≤ B) :
    Runs m (push (nameRegs s N r t) (C x).val) B 4 (encoded C M x) source := by
  let u := push (nameRegs s N r t) (C x).val
  have hi := (C x).isLt
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=(C x).val) rfl (show (C x).val ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  exact Expr.read_ok (add_ok h₂ h₀ (by omega)) (hx x) ((encoded_le ..).trans (by omega))

theorem headCode_ok (s : Mem) (hx : Read C M m r) (x : A) (hr : r+N ≤ t) (ht : t+3*N ≤ B) :
    ∃ w, Cmd.Runs m (push (nameRegs s N r t) (C x).val) B 30 w headCode ∧
      Keeps (t+3*(C x).val) 3 m w ∧ (primary M x → Name C M w t x) := by
  let u := push (nameRegs s N r t) (C x).val
  have hi := (C x).isLt
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=(C x).val) rfl (show (C x).val ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have he := add_ok h₃ (mul_ok (lit_ok _ _ (show 3 ≤ B by omega)) h₀ (by omega)) (by omega)
  have hs := source_ok s hx x hr ht
  have hf : Runs m u B 6 (if encoded C M x=0 then 0 else 1) (branch source (lit 1) (lit 0)) := by
    split
    · next h => rw [h] at hs;exact no_ok hs _ (lit_ok _ _ (Nat.zero_le _))
    · next h => exact yes_ok hs h (lit_ok _ _ (by omega)) _
  obtain ⟨w,hw,hk,hv⟩ := call_triple he (by omega) h₀ hf (lit_ok _ _ (Nat.zero_le _))
  refine ⟨w,hw,hk,fun hp f => ?_⟩
  rw [primary_label C hp f]
  exact hv.atField f

theorem fillHeads_ok (s : Mem) (hx : Read C M m r) (hr : r+N ≤ t) (ht : t+3*N ≤ B) :
    ∃ w, Cmd.Runs m (nameRegs s N r t) B (3+N*33) w fillHeads ∧
      Keeps t (3*N) m w ∧ ∀ x, primary M x → Name C M w t x := by
  let Inv (i : ℕ) (w : Mem) := Keeps t (3*N) m w ∧
    ∀ x, (C x).val < i → primary M x → Name C M w t x
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  let u := nameRegs s N r t
  have step (i : ℕ) (hi : i<N) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 30 w' headCode ∧ Inv (i+1) w' := by
    obtain ⟨x,hx'⟩ := C.surjective ⟨i,hi⟩
    have : (C x).val=i := congrArg Fin.val hx'
    subst i
    have hw' := hx.transfer (w:=w) (fun i hi => hw.1 i (Or.inl (hi.trans_le hr)))
    obtain ⟨w',hr',hk,hv⟩ := headCode_ok s hw' x hr ht
    refine ⟨w',hr',fun i hi' => ?_,fun y hy hp => ?_⟩
    · rw [hk _ (by omega),hw.1 _ hi']
    rcases eq_or_ne y x with h|h
    · exact h.symm ▸ hv (h ▸ hp)
    have hne : (C y).val ≠ (C x).val := fun e => h (C.injective (Fin.ext e))
    exact (hw.2 y (by omega) hp).transfer hk h
  have hn := Expr.slot_ok m 0 (s:=u) (x:=N) rfl (show N ≤ B by omega)
  obtain ⟨w,hw,hk,hv⟩ := Cmd.repeat_const hn Inv init step
  exact ⟨w,hw.mono (by omega),hk,fun x => hv x (C x).isLt⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
