import BSV2.AppendixGridDirectory

/-! Header construction writes only the 3G words of metadata. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}

theorem headerCode_ok (s : Mem) (i : Fin G) (hr : Radices I m r F c)
    (hc : c ≤ h) (hh : h+extent G F ≤ B)
    (hp : Published I m h F i.val) (hN : 0<total I) (hn : total I ≤ B) :
    ∃ w, Cmd.Runs m (push (directoryRegs s G r F h) i.val) B 58 w headerCode ∧
      Keeps (h+3*i.val) 3 m w ∧ Triple w (h+3*i.val) (Radix.sizes I i)
        (Radix.weight (Radix.sizes I) i) (blocksAt h G F i.val) := by
  let u := push (directoryRegs s G r F h) i.val
  have hi := i.isLt
  have h₁ := hr.room
  have h₂ := Nat.mul_le_mul_right F hi.le
  have h₃ : F ≤ G*F := Nat.le_mul_of_pos_left _ (by omega)
  have hh' := hh
  unfold extent at hh'
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=i.val) rfl (show i.val ≤ B by omega)
  have hg := Expr.slot_ok m 1 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have hr' := Expr.slot_ok m 2 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have hf := Expr.slot_ok m 3 (s:=u) (x:=F) rfl (show F ≤ B by omega)
  have ht := Expr.slot_ok m 4 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have hv := lit_ok m u (show 3 ≤ B by omega)
  have he := add_ok ht (mul_ok hv hg (by omega)) (by omega)
  have ha := add_ok he (mul_ok hv (mul_ok h₀ hf (by omega)) (by omega)) (by omega)
  have hx := Expr.read_ok (add_ok hr' h₀ (by omega)) (hr.reads i) ((hr.bound i).trans (by omega))
  exact call_triple (place_ok s m i r F (h:=h) (B:=B) (by omega))
    (by omega) hx (stride_ok s i hr hh hp hN hn) ha

theorem headers_ok (s : Mem) (hr : Radices I m r F c) (hc : c ≤ h)
    (hh : h+extent G F ≤ B) (hN : 0<total I) (hn : total I ≤ B) :
    ∃ w, Cmd.Runs m (directoryRegs s G r F h) B (3+61*G) w headers ∧
      Keeps h (3*G) m w ∧ Published I w h F G := by
  let u := directoryRegs s G r F h
  let Inv (i : ℕ) (w : Mem) := Keeps h (3*G) m w ∧ Published I w h F i
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have step (i : ℕ) (hi : i<G) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 58 w' headerCode ∧ Inv (i+1) w' := by
    let j : Fin G := ⟨i,hi⟩
    have hr' := hr.transfer (w:=w) (fun l hl => hw.1 l (Or.inl (hl.trans_le hc)))
    obtain ⟨w',hrw,hk,hj⟩ := headerCode_ok s j hr' hc hh hw.2 hN hn
    have he : j.val=i := rfl
    refine ⟨w',hrw,fun l hl => ?_,fun k htk => ?_⟩
    · rw [hk _ (by omega),hw.1 _ hl]
    rcases eq_or_ne k j with h|h
    · exact h.symm ▸ hj
    have hne : k.val ≠ j.val := mt Fin.ext h
    exact hw.2.transfer (fun l hl => hk l (Or.inl hl)) k (by omega)
  have hx := Expr.slot_ok m 0 (s:=u) (x:=G) rfl
    (show G ≤ B by unfold extent at hh;omega)
  obtain ⟨w,hw,hv⟩ := Cmd.repeat_const hx Inv init step
  exact ⟨w,hw.mono (by omega),hv⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
