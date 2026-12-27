import BSV2.AppendixGridWordCount

/-!
End-to-end sparse ledger generation from physical Sync.Match rows.
The solver calculates N, the threshold, all arities, strides and
pointers, the two chunk masks and the hit map from primitive words.
The resulting tables can be reused for multiple packed batches.
-/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}

noncomputable abbrev layout (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i))
    (J : Finset (Fin G)) (l : ℕ) :=
  Score.target C (Clock.pairs T) (Clock.pairs M) J l

def compileRegs (s : Mem) (r a a' F h G d j l : ℕ) :=
  duplexRegs (frame s [d,j,l]) r a a' F h G

def compile := Cmd.seq duplex
  (.call [reg 4,next,stop,reg 5,reg 6,reg 7,reg 8,volume] Score.design)

def buildTime (N G F : ℕ) := duplexTime G F+(64+Score.designTime N G)
def buildSize (N G F : ℕ) := 2*extent G F+Score.designSize N G
def ledgerAt (h N G F : ℕ) := Score.cutAt (past h G F) G N

structure Ready (C : Radix.Letters I) (T M : ∀ i, Sync.Match (I i)) (J : Finset (Fin G))
    (l : ℕ) (m : Mem) (h F : ℕ) : Prop where
  both : Both C T M m h F
  design : Score.Design C (Clock.pairs T) (Clock.pairs M) J l m (past h G F)

theorem Ready.ledger (hx : Ready C T M J l m h F) :
    Ledger (layout C T M J l) m (ledgerAt h (total I) G F) := hx.design.ledger

theorem ledger_le (h N G F : ℕ) :
    ledgerAt h N G F+storage N ≤ h+buildSize N G F := by
  apply le_trans (Score.ledger_end ..)
  unfold past buildSize
  omega

theorem Ready.transfer (hx : Ready C T M J l m h F)
    (hk : ∀ i < h+buildSize (total I) G F, w i=m i) :
    Ready C T M J l w h F := by
  refine ⟨hx.both.transfer ?_,hx.design.transfer ?_⟩
  · intro i hi
    unfold past at hi
    exact hk i (by unfold buildSize;omega)
  · exact fun i hi => hk i (hi.trans_le (ledger_le ..))

theorem compile_ok (s : Mem) (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h)
    (hh : h+buildSize (total I) G F ≤ B) (hb : Score.ceiling l G ≤ B)
    (hN : 0<total I) :
    ∃ w, Cmd.Runs m (compileRegs s r a a' F h G d j l) B (buildTime (total I) G F)
        w compile ∧ Keeps h (buildSize (total I) G F) m w ∧
      Ready C T M (chunk G d j) l w h F := by
  let u := compileRegs s r a a' F h G d j l
  let f := frame s [d,j,l]
  have h₁ := chunk_end hd hj
  have h₂ := hj.trans_le (Nat.div_le_self G d)
  have hG : 0<G := by omega
  have ht : past h G F+Score.designSize (total I) G ≤ B := by
    unfold buildSize at hh
    unfold past
    omega
  have hn : total I ≤ B := by unfold Score.designSize at ht;omega
  have hstop : past h G F ≤ B := (Nat.le_add_right ..).trans ht
  obtain ⟨h₄,h₅,_,_⟩ := bounds _ _ _ _ hstop
  obtain ⟨v,rv,kv,yv⟩ := duplex_ok f hx hy hc hstop hG hN hn
  obtain ⟨w,rw',kw,yw⟩ := Score.design_ok u yv.source yv.replay hd hj le_rfl hb ht
  have hl := (Score.ceiling_le l G).2.1.trans hb
  have hh' := Expr.slot_ok v 4 (s:=u) (x:=h) rfl h₄
  have hg := Expr.slot_ok v 5 (s:=u) (x:=G) rfl h₅
  have hd' := Expr.slot_ok v 6 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have hj' := Expr.slot_ok v 7 (s:=u) (x:=j) rfl (show j ≤ B by omega)
  have hl' := Expr.slot_ok v 8 (s:=u) (x:=l) rfl hl
  have hne := next_ok f v r a a' hG hstop
  have hse := add_ok hne (sized_ok f v r a a' hG hstop) hstop
  have hve := volume_ok f r a a' hG hstop yv hN hn
  have hr := Cmd.call_ok (.cons hh' (.cons hne (.cons hse (.cons hg (.cons hd'
    (.cons hj' (.cons hl' (.cons hve .nil)))))))) rw'
  refine ⟨w,Cmd.seq_ok rv hr,fun i hi => ?_,⟨yv.transfer (fun i hi => kw i (Or.inl hi)),yw⟩⟩
  unfold buildSize at hi
  unfold past at kw
  rw [kw _ (by omega),kv _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid.Clock
