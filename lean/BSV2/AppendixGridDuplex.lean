import BSV2.AppendixGridBook

/-! Build a score layer and a replay layer in disjoint adjacent
regions. Their source row matrices may coincide. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}

def duplexRegs (s : Mem) (r a a' F h G : ℕ) := frame s [r,a,a',F,h,G]
def sized := op .add (op .mul (lit 3) (reg 5)) (op .mul (lit 3) (op .mul (reg 5) (reg 3)))
def next := op .add (reg 4) sized
def stop := op .add next sized
def duplex := Cmd.seq (.call [reg 5,reg 0,reg 1,reg 3,reg 4] book)
  (.call [reg 5,reg 0,reg 2,reg 3,next] book)

def past (h G F : ℕ) := h+extent G F+extent G F
def duplexTime (G F : ℕ) := 30+2*bookTime G F

structure Both (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (m : Mem)
    (h F : ℕ) : Prop where
  source : Alphabet C (Clock.pairs T) m h (past h G F)
  replay : Alphabet C (Clock.pairs M) m (h+extent G F) (past h G F)

theorem Both.transfer (hx : Both C T M m h F) (hw : ∀ i < past h G F, w i=m i) :
    Both C T M w h F := ⟨hx.source.transfer hw,hx.replay.transfer hw⟩

theorem bounds (h G F B : ℕ) (hh : past h G F ≤ B) :
    h ≤ B ∧ G ≤ B ∧ h+extent G F ≤ B ∧ G*F ≤ B := by
  simp only [past,extent] at hh ⊢
  omega

theorem sized_ok (s m : Mem) (r a a' : ℕ) (hG : 0<G) (hh : past h G F ≤ B) :
    Runs m (duplexRegs s r a a' F h G) B 9 (extent G F) sized := by
  let u := duplexRegs s r a a' F h G
  have hh' := hh
  unfold past extent at hh'
  have hf : F ≤ G*F := Nat.le_mul_of_pos_left _ hG
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=F) rfl (show F ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have hl := lit_ok m u (show 3 ≤ B by omega)
  exact add_ok (mul_ok hl h₅ (by omega)) (mul_ok hl (mul_ok h₅ h₃ (by omega))
    (by omega)) (by omega)

theorem next_ok (s m : Mem) (r a a' : ℕ) (hG : 0<G) (hh : past h G F ≤ B) :
    Runs m (duplexRegs s r a a' F h G) B 11 (h+extent G F) next :=
  add_ok (Expr.slot_ok m 4 (x:=h) rfl (bounds _ _ _ _ hh).1)
    (sized_ok s m r a a' hG hh) (bounds _ _ _ _ hh).2.2.1

theorem duplex_ok (s : Mem) (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hc : c ≤ h) (hh : past h G F ≤ B) (hG : 0<G)
    (hN : 0<total I) (hn : total I ≤ B) :
    ∃ w, Cmd.Runs m (duplexRegs s r a a' F h G) B (duplexTime G F) w duplex ∧
      Keeps h (2*extent G F) m w ∧ Both C T M w h F := by
  let u := duplexRegs s r a a' F h G
  obtain ⟨hb,hg,hh',hf⟩ := bounds _ _ _ _ hh
  have hF := (Nat.le_mul_of_pos_left _ hG).trans hf
  obtain ⟨v,h₁,k₁,y₁⟩ := book_ok u hx hc hh' hF hN hn
  have hy' := hy.transfer (w:=v) (fun i hi => k₁ i (Or.inl (hi.trans_le hc)))
  obtain ⟨w,h₂,k₂,y₂⟩ := book_ok u hy' (hc.trans (Nat.le_add_right ..)) hh hF hN hn
  have hr := hx.arities.room
  have hs := hx.room
  have ht := hy.room
  have h₀ (w : Mem) := Expr.slot_ok w 0 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have ha := Expr.slot_ok m 1 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have ha' := Expr.slot_ok v 2 (s:=u) (x:=a') rfl (show a' ≤ B by omega)
  have h₃ (w : Mem) := Expr.slot_ok w 3 (s:=u) (x:=F) rfl hF
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=h) rfl hb
  have h₅ (w : Mem) := Expr.slot_ok w 5 (s:=u) (x:=G) rfl hg
  have he := next_ok s v r a a' hG hh
  have hr₁ := Cmd.call_ok (.cons (h₅ m) (.cons (h₀ m) (.cons ha (.cons (h₃ m)
    (.cons h₄ .nil))))) h₁
  have hr₂ := Cmd.call_ok (.cons (h₅ v) (.cons (h₀ v) (.cons ha' (.cons (h₃ v)
    (.cons he .nil))))) h₂
  refine ⟨w,(Cmd.seq_ok hr₁ hr₂).mono (by unfold duplexTime;omega),fun i hi => ?_,
    ⟨(y₁.transfer (fun i hi => k₂ i (Or.inl hi))).extend (Nat.le_add_right ..),y₂⟩⟩
  rw [k₂ _ (by omega),k₁ _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid.Clock
