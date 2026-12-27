import BSV2.AppendixGridHeader

/-! Running all four passes. Only a bounded construction interval may
change. In particular adjacent stage tables and the Appendix A bank
can remain in the same memory throughout. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

def passes : Cmd :=
  .seq (.call [reg 2,reg 3,reg 4,reg 1,reg 7] rawCode)
    (.seq (.call [reg 5,reg 1,reg 7,reg 0] countCode)
      (.seq header (.call [reg 7,reg 5,reg 1,reg 0,op .add (reg 6) (lit 3)] bundle)))

def passesTime (N G : ℕ) :=
  10+rawTime N G + ((8+countTime N)+(23+(12+bundleTime N)))

theorem passes_ok (s : Mem) (hx : Axes D m h g c) (hm : Mask D m v c)
    (hc : c ≤ o) (ho : o+storage (total I) ≤ a)
    (ha : a+3*total I ≤ d) (hd : d+3*(total I+1) ≤ B) :
    ∃ w, Cmd.Runs m (insideRegs s h g G v o (total I) a d) B
        (passesTime (total I) G) w passes ∧
      Keeps o (d+3*(total I+1)-o) m w ∧ Ledger D w o := by
  let u := insideRegs s h g G v o (total I) a d
  unfold storage at ho
  have hh := hx.directory.frame
  have hg := hx.gates
  have hv := hm.room
  have h₀ (z : Mem) := Expr.slot_ok z 0 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have h₁ (z : Mem) := Expr.slot_ok z 1 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=g) rfl (show g ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₅ (z : Mem) := Expr.slot_ok z 5 (s:=u) (x:=v) rfl (show v ≤ B by omega)
  have h₆ (z : Mem) := Expr.slot_ok z 6 (s:=u) (x:=o) rfl (show o ≤ B by omega)
  have h₇ (z : Mem) := Expr.slot_ok z 7 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  obtain ⟨m₁,r₁,k₁,h₁'⟩ := raw_ok u hx (by omega : c ≤ a)
    (by omega : a+3*total I ≤ B) (by omega)
  have run₁ := Cmd.call_ok (.cons h₂ (.cons h₃ (.cons h₄
    (.cons (h₁ m) (.cons (h₇ m) .nil))))) r₁
  have hm₁ := hm.transfer (w:=m₁) (fun i hi => k₁ i (Or.inl (by omega)))
  obtain ⟨m₂,r₂,k₂,h₂'⟩ := counts_ok u (hm₁.extend (by omega)) h₁' ha hd
  have run₂ := Cmd.call_ok (.cons (h₅ m₁) (.cons (h₁ m₁) (.cons (h₇ m₁)
    (.cons (h₀ m₁) .nil)))) r₂
  have hm₂ := hm₁.transfer (w:=m₂) (fun i hi => k₂ i (Or.inl (by omega)))
  have hw₂ : Workspace D m₂ v c a d B :=
    ⟨hm₂,h₁'.transfer (fun i hi => k₂ i (Or.inl (hi.trans_le ha))),h₂',by omega,ha,hd⟩
  obtain ⟨m₃,r₃,k₃,e₀,e₁,e₂⟩ := header_ok s hw₂ (by omega : o+3 ≤ a) h g
  have hw₃ := hw₂.frame k₃ hc (by omega)
  obtain ⟨w,r₄,k₄,h₄'⟩ := bundle_ok hw₃ u (by omega : c ≤ o+3) (by omega)
  have ht := add_ok (h₆ m₃) (lit_ok m₃ u (show 3 ≤ B by omega)) (by omega)
  have run₄ := Cmd.call_ok (.cons (h₇ m₃) (.cons (h₅ m₃) (.cons (h₁ m₃)
    (.cons (h₀ m₃) (.cons ht .nil))))) r₄
  refine ⟨w,Cmd.seq_ok run₁ (Cmd.seq_ok run₂ (Cmd.seq_ok r₃ run₄)),fun i hi => ?_,
    h₄'.ledger ?_ ?_ ?_⟩
  · rw [k₄ _ (by omega),k₃ _ (by omega),k₂ _ (by omega),k₁ _ (by omega)]
  · rw [k₄ _ (Or.inl (by omega)),e₀]
  · rw [k₄ _ (Or.inl (by omega)),e₁]
  · rw [k₄ _ (Or.inl (by omega)),e₂]

end BSV2.Appendix.Gen.Emit.Grid
