import BSV2.AppendixGridHeaders

/-! Build all ragged letter rows, reading only N_i valid words of
each row even when F is larger. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]

def bookRegs (s : Mem) (G r a F h : ℕ) := frame s [G,r,a,F,h]
def inputRow := op .add (reg 3) (op .mul (reg 0) (reg 4))
def outputRow := Expr.load (op .add (op .add (reg 5) (op .mul (lit 3) (reg 0))) (lit 2))
def atAxis := Cmd.call [indexE 2 (reg 0),inputRow,outputRow] nameAxis
def allAxes := Cmd.repeatN (reg 0) atAxis

theorem atAxis_ok (s : Mem) (hx : Rows C M m r a F c) (hc : c ≤ h)
    (hp : Published I m h F G) (hh : h+extent G F ≤ B) (i : Fin G) :
    ∃ w, Cmd.Runs m (push (bookRegs s G r a F h) i.val) B (26+F*72) w atAxis ∧
      Keeps (blocksAt h G F i.val) (3*Radix.sizes I i) m w ∧
      Named (C i) (M i) w (blocksAt h G F i.val) := by
  let u := push (bookRegs s G r a F h) i.val
  have hi := i.isLt
  have h₁ := hx.arities.room
  have h₂ := Nat.mul_le_mul_right F hi.le
  have h₃ : F ≤ G*F := Nat.le_mul_of_pos_left _ (by omega)
  have h₄ := hx.room
  have h₅ := hx.arities.bound i
  have h₆ := hx.site i
  have h₇ := (hp _ hi).third
  have hl : h ≤ blocksAt h G F i.val := by unfold blocksAt first;omega
  have hd : blocksAt h G F i.val + 3*Radix.sizes I i ≤ B := by
    have he := blocks_mono h G F i.isLt
    rw [blocks_step,blocks_end] at he
    omega
  unfold extent at hh
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=i.val) rfl (show i.val ≤ B by omega)
  have hr := Expr.slot_ok m 2 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have ha := Expr.slot_ok m 3 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have hf := Expr.slot_ok m 4 (s:=u) (x:=F) rfl (show F ≤ B by omega)
  have ht := Expr.slot_ok m 5 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have hv := lit_ok m u (show 3 ≤ B by omega)
  have hz := add_ok ht (mul_ok hv h₀ (by omega)) (by omega)
  have he := add_ok hz (lit_ok m u (show 2 ≤ B by omega)) (by omega)
  have hy := Expr.read_ok he h₇ (by omega)
  have hs := add_ok ha (mul_ok h₀ hf (by omega)) (by omega)
  have hn := Expr.read_ok (add_ok hr h₀ (by omega)) (hx.arities.reads i) (by omega)
  obtain ⟨w,hw,hk,hv'⟩ := nameAxis_ok u (hx.entries i) (by omega) hd
  exact ⟨w,(Cmd.call_ok (.cons hn (.cons hs (.cons hy .nil))) hw).mono (by omega),hk,hv'⟩

def Signed (C : Radix.Letters I) (M : ∀ i, Sync.Match (I i)) (m : Mem)
    (h F j : ℕ) :=
  ∀ i : Fin G, i.val < j → Named (C i) (M i) m (blocksAt h G F i.val)

theorem allAxes_ok (s : Mem) (hx : Rows C M m r a F c) (hc : c ≤ h)
    (hp : Published I m h F G) (hh : h+extent G F ≤ B) :
    ∃ w, Cmd.Runs m (bookRegs s G r a F h) B (3+G*(29+F*72)) w allAxes ∧
      Keeps (first h G) (3*(G*F)) m w ∧ Signed C M w h F G := by
  let u := bookRegs s G r a F h
  let Inv (i : ℕ) (w : Mem) := Keeps (first h G) (3*(G*F)) m w ∧ Signed C M w h F i
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have step (i : ℕ) (hi : i<G) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B (26+F*72) w' atAxis ∧ Inv (i+1) w' := by
    let j : Fin G := ⟨i,hi⟩
    have hx' := hx.transfer (w:=w)
      (fun l hl => hw.1 l (Or.inl (by unfold first;omega)))
    have hp' := hp.transfer (w:=w) (fun l hl => hw.1 l (Or.inl hl))
    obtain ⟨w',hrw,hk,hy⟩ := atAxis_ok s hx' hc hp' hh j
    have he : j.val=i := rfl
    refine ⟨w',hrw,fun l hl => ?_,fun k htk => ?_⟩
    · have hb := hx.arities.bound j
      have hf := Nat.mul_le_mul_right F j.isLt
      rw [Nat.succ_mul] at hf
      unfold blocksAt at hk
      rw [hk _ (by omega),hw.1 _ hl]
    rcases eq_or_ne k j with h'|h'
    · exact h'.symm ▸ hy
    have hne : k.val ≠ j.val := mt Fin.ext h'
    have ht : k.val < i := by omega
    have hle := blocks_mono h G F (show k.val+1 ≤ j.val by omega)
    rw [blocks_step] at hle
    have hb := hx.arities.bound k
    exact (hw.2 k ht).transfer (fun l hl => hk l (Or.inl (by omega)))
  have hn := Expr.slot_ok m 0 (s:=u) (x:=G) rfl
    (show G ≤ B by unfold extent at hh;omega)
  obtain ⟨w,hw,hv⟩ := Cmd.repeat_const hn Inv init step
  exact ⟨w,hw.mono (by rw [show 26+F*72+3=29+F*72 by omega];omega),hv⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
