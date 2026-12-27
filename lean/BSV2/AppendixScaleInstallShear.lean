import BSV2.AppendixScaleTicketWrite

/-! Install a paired ticket from raw matching rows. The list construction
and all three descriptor stores are performed by the same RAM command. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {B G F r raw h g mask c o e : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
  {M : ∀ i, Sync.Match (I i)}
variable {b U : ℕ} {E : Type} [CommRing E] [Algebra (ZMod b) E]

def installShearRegs (s : Mem) (G r raw F h g mask o N e : ℕ) :=
  frame s [G,r,raw,F,h,g,mask,o,N,e]

def installShear := Cmd.seq
  (.call [reg 0,reg 1,reg 2,reg 3,reg 4] Grid.Clock.book)
  (.seq (.call [reg 4,reg 5,reg 0,reg 6,reg 7,reg 8] Grid.prepare)
    (.call [reg 9,lit 1,reg 7,lit 0] writeTicket))

def installShearTime (G F N : ℕ) :=
  43+Grid.Clock.bookTime G F+Grid.prepareTime N G

theorem installShear_ok (s : Mem) (W : PowerVec (ZMod b) E U) (hw : Whole J S)
    (hr : Grid.Clock.Rows C M m r raw F c)
    (hm : Grid.Mask (layout C (Grid.Clock.pairs M) hw) m mask c)
    (hg : g+G≤c) (gate : ∀ i : Fin G, m (g+i.val)=if i∈J then 1 else 0)
    (hc : c≤h) (hb : h+Grid.Clock.extent G F≤o) (hF : F≤B)
    (hN : 0<total I) (ho : o+Grid.reserved (total I)≤B) (he : e+3≤h) :
    ∃ v, Cmd.Runs m (installShearRegs s G r raw F h g mask o (total I) e)
        B (installShearTime G F (total I)) v installShear ∧
      InstallFrame e h (o+Grid.reserved (total I)) m v ∧ (Ticket.shear (Grid.Clock.pairs M) o : Ticket I E).Words v e ∧
      (Ticket.shear (Grid.Clock.pairs M) o).Booked W C hw v (o+Grid.reserved (total I)) := by
  let f := installShearRegs s G r raw F h g mask o (total I) e
  have hsize := hr.arities.room
  have hraw := hr.room
  have hmask := hm.room
  have hstore := Grid.storage_le (total I)
  have hn : total I≤B := by
    unfold Grid.reserved at ho
    omega
  have hbook : h+Grid.Clock.extent G F≤B := by omega
  obtain ⟨m₁,h₁,k₁,ha⟩ := Grid.Clock.book_ok f hr hc hbook hF hN hn
  have ha' := ha.extend hb
  have gate' (i : Fin G) : m₁ (g+i.val)=if i∈J then 1 else 0 := by
    rw [k₁ _ (Or.inl (by have := i.isLt; omega)),gate]
  have hx : Grid.Axes (layout C (Grid.Clock.pairs M) hw) m₁ h g o :=
    ha'.forAxes (eligible_of_whole hw) (by omega) gate'
  have hm' := (hm.transfer (fun i hi => k₁ i (Or.inl (by omega)))).extend (show c≤o by omega)
  obtain ⟨m₂,h₂,k₂,hl⟩ := Grid.prepare_ok f hx hm' le_rfl ho
  let x : Ticket I E := .shear (Grid.Clock.pairs M) o
  have hov : o≤B := by omega
  obtain ⟨m₃,h₃,k₃,hs⟩ := writeTicket_ok (m:=m₂) f x (show e+3≤B by omega) hov (Nat.zero_le _)
  have aᵣ (x : Mem) (i y : ℕ) (ht : f i=y) (hy : y≤B) := slot_ok x i (s:=f) ht hy
  have hh : h≤B := by omega
  have hG : G≤B := by omega
  have args₁ : Args m f B 10 [G,r,raw,F,h] [reg 0,reg 1,reg 2,reg 3,reg 4] :=
    .cons (aᵣ m 0 G rfl hG) (.cons (aᵣ m 1 r rfl (by omega))
      (.cons (aᵣ m 2 raw rfl (by omega)) (.cons (aᵣ m 3 F rfl hF)
        (.cons (aᵣ m 4 h rfl hh) .nil))))
  have args₂ : Args m₁ f B 12 [h,g,G,mask,o,total I] [reg 4,reg 5,reg 0,reg 6,reg 7,reg 8] :=
    .cons (aᵣ m₁ 4 h rfl hh) (.cons (aᵣ m₁ 5 g rfl (by omega))
      (.cons (aᵣ m₁ 0 G rfl hG) (.cons (aᵣ m₁ 6 mask rfl (by omega))
        (.cons (aᵣ m₁ 7 o rfl hov) (.cons (aᵣ m₁ 8 (total I) rfl hn) .nil)))))
  have args₃ : Args m₂ f B 8 [e,1,o,0] [reg 9,lit 1,reg 7,lit 0] :=
    .cons (aᵣ m₂ 9 e rfl (by omega)) (.cons (lit_ok m₂ f (show 1≤B by omega))
      (.cons (aᵣ m₂ 7 o rfl hov) (.cons (lit_ok m₂ f (Nat.zero_le _)) .nil)))
  refine ⟨m₃,(Cmd.seq_ok (Cmd.call_ok args₁ h₁) (Cmd.seq_ok (Cmd.call_ok args₂ h₂)
    (Cmd.call_ok args₃ h₃))).mono ?_, ?_, hs, ?_⟩
  · unfold installShearTime
    omega
  · intro i hentry htable
    exact (k₃ i hentry).trans ((k₂ i (by omega)).trans (k₁ i (by omega)))
  · exact ⟨by omega,hl.transfer (fun i hi _ => k₃ i (Or.inr (by omega)))⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
