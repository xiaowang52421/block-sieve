import BSV2.AppendixGridSwitches

/-! Generate both axis bitmaps and the selected-address bitmap. No
membership stream or integer score is part of the input. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

omit [∀ i, DecidableEq (I i)] in
theorem Alphabet.extend (hx : Alphabet C Q m h c) (hc : c ≤ u) :
    Alphabet C Q m h u := by
  obtain ⟨⟨hf,hr,hs,ha⟩,hv⟩ := hx
  exact ⟨⟨hf.trans hc,hr,hs,fun i => (ha i).trans hc⟩,hv⟩

omit [∀ i, DecidableEq (I i)] in
theorem Alphabet.transfer (hx : Alphabet C Q m h c) (hw : ∀ i < c, w i=m i) :
    Alphabet C Q w h c := by
  refine ⟨hx.directory.transfer hw,fun i x f => ?_⟩
  have hh := hx.directory.frame
  have hp : pointer w h i.val = pointer m h i.val := hw _ (by have := i.isLt;omega)
  rw [hp,hw _ (hx.directory.entry_lt C i x f),hx.cell]

variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score

def selectRegs (s : Mem) (h g G d j l N : ℕ) := frame s [h,g,G,d,j,l,N]
def maskAt (g G : ℕ) := g+2*G
def cutAt (g G N : ℕ) := maskAt g G+N

def select : Cmd :=
  .seq (.call [reg 2,reg 1,reg 3,reg 4] switches)
    (.call [reg 0,reg 1,reg 2,op .mul (op .mul (lit 4096) (reg 3)) (reg 5),
      op .add (reg 1) (op .mul (lit 2) (reg 2)),reg 6] hitFill)

def selectTime (N G : ℕ) := 8+gateTime G + (20+hitTime N G)

theorem select_ok (Q : Pairs I) (s : Mem) (hx : Alphabet C T m h c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ g) (hb : ceiling l G ≤ B)
    (ho : cutAt g G (total I) ≤ B) :
    ∃ w, Cmd.Runs m (selectRegs s h g G d j l (total I)) B
        (selectTime (total I) G) w select ∧
      Keeps g (2*G+total I) m w ∧ Marks (chunk G d j) w g ∧
      Mask (target C T Q (chunk G d j) l) w (maskAt g G) (cutAt g G (total I)) := by
  let u := selectRegs s h g G d j l (total I)
  let J := chunk G d j
  have he := chunk_end hd hj
  have hi := hj.trans_le (Nat.div_le_self G d)
  have hh := hx.directory.frame
  obtain ⟨hz,hl,_,hp,ht⟩ := safe d G l (by omega) hb
  unfold cutAt maskAt at ho
  obtain ⟨z,hr₁,hk₁,hm₁⟩ := switches_ok u m hd hj (by omega : g+2*G ≤ B)
  have hy := hx.transfer (w:=z) (fun i hi => hk₁ i (Or.inl (hi.trans_le hc)))
  have hax : Axes (scored C T J) z h g (maskAt g G) :=
    (hy.extend (by unfold maskAt;omega)).forAxes (eligible_all J)
      (by unfold maskAt;omega) hm₁.on
  obtain ⟨w,hr₂,hk₂,hm₂⟩ := hitFill_ok Q u hax le_rfl ho hb
  have h₀ := Expr.slot_ok z 0 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have h₁ (w : Mem) := Expr.slot_ok w 1 (s:=u) (x:=g) rfl (show g ≤ B by omega)
  have h₂ (w : Mem) := Expr.slot_ok w 2 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₃ (w : Mem) := Expr.slot_ok w 3 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=j) rfl (show j ≤ B by omega)
  have h₅ := Expr.slot_ok z 5 (s:=u) (x:=l) rfl hl
  have h₆ := Expr.slot_ok z 6 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have hd' := mul_ok (mul_ok (lit_ok z u hz) (h₃ z) hp) h₅ ht
  have hv := add_ok (h₁ z) (mul_ok (lit_ok z u (show 2 ≤ B by omega)) (h₂ z)
    (by omega)) (by omega)
  have ha := Cmd.call_ok (.cons (h₂ m) (.cons (h₁ m) (.cons (h₃ m) (.cons h₄ .nil)))) hr₁
  have heJ : J.card = d := chunk_card hd hj
  rw [heJ] at hr₂
  have hf := Cmd.call_ok (.cons h₀ (.cons (h₁ z) (.cons (h₂ z) (.cons hd'
    (.cons hv (.cons h₆ .nil)))))) hr₂
  unfold maskAt at hk₂
  refine ⟨w,Cmd.seq_ok ha hf,fun i hh => ?_,⟨?_,?_⟩,hm₂⟩
  · rw [hk₂ _ (by omega),hk₁ _ (by omega)]
  · intro i
    rw [hk₂ _ (Or.inl (by have := i.isLt;omega)),hm₁.on]
  · intro i
    rw [hk₂ _ (Or.inl (by have := i.isLt;omega)),hm₁.off]

end Score
end BSV2.Appendix.Gen.Emit.Grid
