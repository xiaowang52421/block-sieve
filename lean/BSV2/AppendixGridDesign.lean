import BSV2.AppendixGridSelect

/-! One physical pair of alphabets suffices to select the sparse
rows, decide which axes participate, and generate the entire replay
ledger. The resulting bitmaps remain available to other stages. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score
variable {z : ℕ}

def designRegs (s : Mem) (h z g G d j l N : ℕ) := frame s [h,z,g,G,d,j,l,N]

def maskIndex := op .add (reg 2) (op .mul (lit 2) (reg 3))

def design : Cmd :=
  .seq (.call [reg 0,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7] select)
    (.call [reg 1,op .add (reg 2) (reg 3),reg 3,maskIndex,
      op .add maskIndex (reg 7),reg 7] prepare)

def designTime (N G : ℕ) := 14+selectTime N G+(24+prepareTime N G)
def designSize (N G : ℕ) := 2*G+N+reserved N

structure Design (C : Radix.Letters I) (T Q : Pairs I) (J : Finset (Fin G))
    (l : ℕ) (m : Mem) (g : ℕ) : Prop where
  marks : Marks J m g
  mask : Mask (target C T Q J l) m (maskAt g G) (cutAt g G (total I))
  ledger : Ledger (target C T Q J l) m (cutAt g G (total I))

theorem design_ok (s : Mem) (hx : Alphabet C T m h c) (hy : Alphabet C Q m z c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ g) (hb : ceiling l G ≤ B)
    (ho : g+designSize (total I) G ≤ B) :
    ∃ w, Cmd.Runs m (designRegs s h z g G d j l (total I)) B
        (designTime (total I) G) w design ∧
      Keeps g (designSize (total I) G) m w ∧ Design C T Q (chunk G d j) l w g := by
  let u := designRegs s h z g G d j l (total I)
  let D := target C T Q (chunk G d j) l
  let o := cutAt g G (total I)
  have hh := hx.directory.frame
  have hz := hy.directory.frame
  have he := chunk_end hd hj
  have hi := hj.trans_le (Nat.div_le_self G d)
  have hl := (ceiling_le l G).2.1.trans hb
  have h₂ := (ceiling_le l G).1.trans hb
  have hep : o = g+2*G+total I := rfl
  unfold designSize at ho
  obtain ⟨r,hr,kr,hm,hv⟩ := select_ok Q u hx hd hj hc hb (by change o ≤ B;omega)
  have hz' := hy.transfer (w:=r) (fun i hi => kr i (Or.inl (hi.trans_le hc)))
  have ha : Axes D r z (g+G) o :=
    (hz'.extend (by omega)).forAxes (eligible_hits (signs T) (chunk G d j) l)
      (by omega) hm.off
  obtain ⟨w,hw,kw,hw'⟩ := prepare_ok (B:=B) u ha hv le_rfl (by omega)
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have h₁ := Expr.slot_ok r 1 (s:=u) (x:=z) rfl (show z ≤ B by omega)
  have h₂' (w : Mem) := Expr.slot_ok w 2 (s:=u) (x:=g) rfl (show g ≤ B by omega)
  have h₃ (w : Mem) := Expr.slot_ok w 3 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=u) (x:=j) rfl (show j ≤ B by omega)
  have h₆ := Expr.slot_ok m 6 (s:=u) (x:=l) rfl hl
  have h₇ (w : Mem) := Expr.slot_ok w 7 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have hb₁ := add_ok (h₂' r) (h₃ r) (by omega)
  have hb₂ := add_ok (h₂' r) (mul_ok (lit_ok r u (show 2 ≤ B by omega)) (h₃ r)
    (by omega)) (by omega)
  have hb₃ := add_ok hb₂ (h₇ r) (by omega)
  have run₁ := Cmd.call_ok (.cons h₀ (.cons (h₂' m) (.cons (h₃ m) (.cons h₄
    (.cons h₅ (.cons h₆ (.cons (h₇ m) .nil))))))) hr
  have run₂ := Cmd.call_ok (.cons h₁ (.cons hb₁ (.cons (h₃ r)
    (.cons hb₂ (.cons hb₃ (.cons (h₇ r) .nil)))))) hw
  change Keeps o (reserved (total I)) r w at kw
  refine ⟨w,Cmd.seq_ok run₁ run₂,fun i hx => ?_,⟨⟨?_,?_⟩,?_,hw'⟩⟩
  · unfold designSize at hx
    rw [kw _ (by omega),kr _ (by omega)]
  · intro i
    rw [kw _ (Or.inl (by have := i.isLt;omega)),hm.on]
  · intro i
    rw [kw _ (Or.inl (by have := i.isLt;omega)),hm.off]
  · exact hv.transfer (fun i hi => kw i (Or.inl hi))

end Score
end BSV2.Appendix.Gen.Emit.Grid
