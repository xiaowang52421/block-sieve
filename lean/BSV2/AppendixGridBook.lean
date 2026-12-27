import BSV2.AppendixGridMatchRows

/-!
This compiler converts the physically stored partial injection of
each synchronized tick to the actual triple layout consumed by the
grid solver. All dependence on the indexing of Sync.Match.heads is
eliminated by the record correctness proofs.
-/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]

noncomputable def pairs (M : ∀ i, Sync.Match (I i)) : Pairs I := fun i => (M i).paired

theorem words (hp : Published I m h F G) (hs : Signed C M m h F G)
    (hr : Radices I m r F c) :
    Alphabet C (pairs M) m h (h+extent G F) := by
  refine ⟨hp.directory hr,fun i x f => ?_⟩
  have he : pointer m h i.val = blocksAt h G F i.val := (hp i i.isLt).third
  rw [he]
  exact hs _ i.isLt x f

def book := Cmd.seq (.call [reg 0,reg 1,reg 3,reg 4] headers) allAxes
def bookTime (G F : ℕ) := 14+G*(90+F*72)

theorem book_ok (s : Mem) (hx : Rows C M m r a F c) (hc : c ≤ h)
    (hh : h+extent G F ≤ B) (hF : F ≤ B) (hN : 0<total I) (hn : total I ≤ B) :
    ∃ w, Cmd.Runs m (bookRegs s G r a F h) B (bookTime G F) w book ∧
      Keeps h (extent G F) m w ∧ Alphabet C (pairs M) w h (h+extent G F) := by
  let u := bookRegs s G r a F h
  have h₁ := hx.arities.room
  have h₂ := hx.room
  have h₃ : h+3*G ≤ B := by unfold extent at hh;omega
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have hr := Expr.slot_ok m 1 (s:=u) (x:=r) rfl (show r ≤ B by omega)
  have ht := Expr.slot_ok m 4 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  obtain ⟨v,hv,hk,hp⟩ := headers_ok u hx.arities hc hh hN hn
  have hy := hx.transfer (w:=v) (fun i hi => hk i (Or.inl (hi.trans_le hc)))
  obtain ⟨w,hw,hk',hs⟩ := allAxes_ok s hy hc hp hh
  have hx' := hy.transfer (w:=w)
    (fun i hi => hk' i (Or.inl (by unfold first;omega)))
  have hp' := hp.transfer (w:=w) (fun i hi => hk' i (Or.inl hi))
  have hf := Expr.slot_ok m 3 (s:=u) (x:=F) rfl hF
  have hrun := Cmd.call_ok (.cons h₀ (.cons hr (.cons hf (.cons ht .nil)))) hv
  refine ⟨w,(Cmd.seq_ok hrun hw).mono (by unfold bookTime; exact le_of_eq (by ring)),
    fun i hi => ?_,words hp' hs hx'.arities⟩
  unfold extent at hi
  unfold first at hk'
  rw [hk' _ (by omega),hk _ (by omega)]

end BSV2.Appendix.Gen.Emit.Grid.Clock
