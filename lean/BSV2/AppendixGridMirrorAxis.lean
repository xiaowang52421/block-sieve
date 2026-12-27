import BSV2.AppendixGridMirror

/-! Zero the output, then scatter one word for each nonzero row.
Only valid letters are scanned, including in a padded rectangular table. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G F N B r a t c i j : ℕ} {m v w : Mem}
variable {A : Type} {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

def target := op .add (reg 3) (op .sub source (lit 1))
def put := Cmd.branch source (.store target (op .add (reg 0) (lit 1))) .skip
def scatter := Cmd.repeatN (reg 0) put
def invert := Cmd.seq (zeros 2 0) scatter

theorem encoded_ok (s : Mem) (hx : Read C M m r) (hr : r+N≤t) (ht : t+N≤B) (x : A) :
    Runs m (push (nameRegs s N r t) (C x).val) B 4 (encoded C M x) source := by
  let u := push (nameRegs s N r t) (C x).val
  have hi := (C x).isLt
  have h₀ := slot_ok m 0 (s:=u) (x:=(C x).val) rfl (show (C x).val≤B by omega)
  have h₂ := slot_ok m 2 (s:=u) (x:=r) rfl (show r≤B by omega)
  exact read_ok (add_ok h₂ h₀ (by omega)) (hx x) ((encoded_le ..).trans (by omega))

structure Partial (C : A ≃ Fin N) (M : Sync.Match A) (m : Mem) (t i : ℕ) (v : Mem) : Prop where
  keeps : Keeps t N m v
  zero : ∀ y, primary M y → v (t+(C y).val)=0
  hit : ∀ x y, (C x).val < i → M.get x=some y → v (t+(C y).val)=(C x).val+1

theorem Partial.step (s : Mem) (hx : Read C M m r) (hr : r+N≤t) (ht : t+N≤B)
    (hv : Partial C M m t (C x).val v) :
    ∃ w, Cmd.Runs v (push (nameRegs s N r t) (C x).val) B 18 w put ∧
      Partial C M m t ((C x).val+1) w := by
  let g := push (nameRegs s N r t) (C x).val
  have hv' := hx.transfer (w:=v) (fun j hj => hv.keeps j (Or.inl (hj.trans_le hr)))
  have hs := encoded_ok s hv' hr ht x
  cases he : M.get x with
  | none =>
    simp only [encoded,he] at hs
    refine ⟨v,(Cmd.no_ok hs _ (Cube.skip_ok v g B)).mono (by decide),hv.keeps,hv.zero,
      fun z y hz hy => ?_⟩
    have hne : (C z).val ≠ (C x).val := by
      intro e
      obtain rfl := C.injective (Fin.ext e)
      rw [he] at hy
      contradiction
    exact hv.hit z y (by omega) hy
  | some y =>
    simp only [encoded,he] at hs
    have hi := (C x).isLt
    have hj := (C y).isLt
    have h₀ := slot_ok v 0 (s:=g) (x:=(C x).val) rfl (show (C x).val≤B by omega)
    have h₃ := slot_ok v 3 (s:=g) (x:=t) rfl (show t≤B by omega)
    have h₁ := lit_ok v g (show 1≤B by omega)
    have hd := sub_ok hs h₁
    rw [Nat.add_sub_cancel] at hd
    have store := Cmd.store_ok (add_ok h₃ hd (by omega)) (add_ok h₀ h₁ (by omega))
    refine ⟨_,Cmd.yes_ok hs (Nat.succ_ne_zero _) store _,?_,?_,?_⟩
    · exact hv.keeps.trans (Keeps.write_at (by omega) (by omega) _)
    · intro z hz
      have hn : (C z).val≠(C y).val := fun h => hz x ((C.injective (Fin.ext h)).symm ▸ he)
      rw [write,ite_eq_right (by omega),hv.zero z hz]
    · intro z y' hz hy
      rcases eq_or_ne y' y with h|h
      · subst y'
        have := M.once _ _ _ hy he
        subst z
        simp [write]
      have hn : (C y').val ≠ (C y).val := fun h' => h (C.injective (Fin.ext h'))
      have hne : (C z).val ≠ (C x).val := by
        intro e
        obtain rfl := C.injective (Fin.ext e)
        exact h (Option.some.inj (hy.symm.trans he))
      rw [write,ite_eq_right (by omega)]
      exact hv.hit z y' (by omega) hy

theorem invert_ok (s : Mem) (hx : Read C M m r) (hr : r+N≤t) (ht : t+N≤B) :
    ∃ w, Cmd.Runs m (nameRegs s N r t) B (6+N*29) w invert ∧
      Keeps t N m w ∧ Read C (flip M) w t := by
  let g := nameRegs s N r t
  obtain ⟨v,hv,hk,hz⟩ := zeros_ok (a:=t) (N:=N) (s:=g) (i:=2) (j:=0) m rfl rfl ht
  have init : Partial C M m t 0 v :=
    ⟨hk,fun y _ => hz _ (C y).isLt,fun _ _ he => (Nat.not_lt_zero _ he).elim⟩
  have step (i : ℕ) (hi : i<N) (w : Mem) (hw : Partial C M m t i w) :
      ∃ w', Cmd.Runs w (push g i) B 18 w' put ∧ Partial C M m t (i+1) w' := by
    obtain ⟨x,h⟩ := C.surjective ⟨i,hi⟩
    have e : (C x).val=i := congrArg Fin.val h
    subst i
    exact hw.step s hx hr ht
  have hn := slot_ok v 0 (s:=g) (x:=N) rfl (show N≤B by omega)
  obtain ⟨w,hw,hout⟩ := Cmd.repeat_const hn (Partial C M m t) init step
  refine ⟨w,(Cmd.seq_ok hv hw).mono (by omega),hout.keeps,fun y => ?_⟩
  unfold encoded
  cases he : (flip M).get y with
  | none => exact hout.zero y (flip_none.mp he)
  | some x => exact hout.hit x y (C x).isLt (flip_some.mp he)

end BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
