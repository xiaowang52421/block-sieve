import BSV2.AppendixGridMirrorCopy

/-! One physical rectangular matching table for the requested sign. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G F N B r a t c i j : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}

def regs (s : Mem) (G r a F t : ℕ) (neg : Bool) := frame s [G,r,a,F,t,neg.toNat]
def output := op .add (reg 5) (op .mul (reg 0) (reg 4))
def axis := Cmd.call [indexE 2 (reg 0),inputRow,output,reg 6] reverseOrCopy
def rows := Cmd.repeatN (reg 0) axis
def time (G F : ℕ) := 3+G*(30+F*29)

theorem end_row (t F : ℕ) (i : Fin G) : t+i.val*F+F ≤ t+G*F := by
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right F i.isLt) t

theorem axis_ok (s : Mem) (neg : Bool) (hx : Rows C M m r a F c)
    (hc : c≤t) (ht : t+G*F≤B) (i : Fin G) :
    ∃ w, Cmd.Runs m (push (regs s G r a F t neg) i.val) B (27+F*29) w axis ∧
      Keeps (t+i.val*F) (Radix.sizes I i) m w ∧
      Read (C i) (orient neg M i) w (t+i.val*F) := by
  let g := push (regs s G r a F t neg) i.val
  have hi := i.isLt
  have h₁ := hx.arities.room
  have h₂ := hx.room
  have h₃ := hx.arities.bound i
  have h₄ := hx.site i
  have h₅ := end_row t F i
  have h₀ := slot_ok m 0 (s:=g) (x:=i.val) rfl (show i.val ≤ B by omega)
  have hr := slot_ok m 2 (s:=g) (x:=r) rfl (show r ≤ B by omega)
  have ha := slot_ok m 3 (s:=g) (x:=a) rfl (show a ≤ B by omega)
  have hf := slot_ok m 4 (s:=g) (x:=F) rfl (show F ≤ B by omega)
  have ho := slot_ok m 5 (s:=g) (x:=t) rfl (show t ≤ B by omega)
  have hs := slot_ok m 6 (s:=g) (x:=neg.toNat) rfl (neg.toNat_le.trans (by omega : 1≤B))
  have hn := read_ok (add_ok hr h₀ (by omega)) (hx.arities.reads i) (by omega)
  have hm := mul_ok h₀ hf (by omega)
  have args : Args m g B 19 [Radix.sizes I i,a+i.val*F,t+i.val*F,neg.toNat]
      [indexE 2 (reg 0),inputRow,output,reg 6] :=
    .cons hn (.cons (add_ok ha hm (by omega)) (.cons (add_ok ho hm (by omega)) (.cons hs .nil)))
  obtain ⟨w,hw,hk,hout⟩ := reverseOrCopy_ok (t:=t+i.val*F) (B:=B)
    g neg (hx.entries i) (by omega) (by omega) (by omega)
  exact ⟨w,(Cmd.call_ok args hw).mono (by omega),hk,hout⟩

theorem rows_ok (s : Mem) (neg : Bool) (hx : Rows C M m r a F c)
    (hc : c≤t) (ht : t+G*F≤B) :
    ∃ w, Cmd.Runs m (regs s G r a F t neg) B (time G F) w rows ∧
      Keeps t (G*F) m w ∧ Rows C (orient neg M) w r t F (t+G*F) := by
  let g := regs s G r a F t neg
  let Inv := fun j w => Keeps t (G*F) m w ∧
    ∀ i : Fin G, i.val < j → Read (C i) (orient neg M i) w (t+i.val*F)
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ he => (Nat.not_lt_zero _ he).elim⟩
  have step (j : ℕ) (hj : j<G) (v : Mem) (hv : Inv j v) :
      ∃ w, Cmd.Runs v (push g j) B (27+F*29) w axis ∧ Inv (j+1) w := by
    let i : Fin G := ⟨j,hj⟩
    have he : i.val=j := rfl
    have hxv := hx.transfer (w:=v) (fun a ha => hv.1 a (Or.inl (ha.trans_le hc)))
    obtain ⟨w,hw,hk,hout⟩ := axis_ok s neg hxv hc ht i
    have h₁ := end_row t F i
    have h₂ := hx.arities.bound i
    refine ⟨w,hw,hv.1.trans (hk.subset (by omega) (by omega)),fun l hl => ?_⟩
    rcases eq_or_ne l i with h|h
    · exact h.symm ▸ hout
    have hne : l.val≠i.val := mt Fin.ext h
    have hlt : l.val<j := by omega
    have hbefore := Nat.mul_le_mul_right F (show l.val < i.val from hlt)
    rw [Nat.succ_mul] at hbefore
    have hb := hx.arities.bound l
    exact (hv.2 l hlt).transfer (fun a ha => hk a (Or.inl (by omega)))
  have hn := slot_ok m 0 (s:=g) (x:=G) rfl (show G≤B by have := hx.arities.room;omega)
  obtain ⟨w,hw,hk,hout⟩ := Cmd.repeat_const hn Inv init step
  have ha := hx.arities.transfer (w:=w) (fun i hi => hk i (Or.inl (hi.trans_le hc)))
  refine ⟨w,hw.mono ?_,hk,⟨⟨ha.room.trans (by omega),ha.bound,ha.reads⟩,
    le_rfl,fun i => hout i i.isLt⟩⟩
  unfold time
  rw [show 27+F*29+3=30+F*29 by omega]
  omega

end BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
