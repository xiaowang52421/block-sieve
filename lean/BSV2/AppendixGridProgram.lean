import BSV2.AppendixGridPrepare

/-! Uniform whole-grid setup. Register order is [h,g,G,v,o,N].
All temporary addresses are computed by the program from o and N.
The full scan is paid once, not on each packed transform. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

def prepare : Cmd :=
  .save (op .add (op .add (reg 4) (lit 3)) (op .mul (lit 3) (reg 5)))
    (.save (op .add (reg 0) (op .mul (lit 3) (reg 6))) passes)

def reserved (N : ℕ) := 9*N+6

def prepareTime (N G : ℕ) := 451+282*N+261*N*G

theorem prepareTime_eq (N G : ℕ) : prepareTime N G = 14+passesTime N G := by
  unfold prepareTime passesTime rawTime columnTime countTime Counter.scanTime
    bundleTime Field.writeTime
  ring

theorem storage_le (N : ℕ) : storage N ≤ reserved N := by
  unfold storage reserved
  omega

theorem prepare_ok (s : Mem) (hx : Axes D m h g c) (hm : Mask D m v c)
    (hc : c ≤ o) (hb : o+reserved (total I) ≤ B) :
    ∃ w, Cmd.Runs m (prepareRegs s h g G v o (total I)) B (prepareTime (total I) G) w prepare ∧
      Keeps o (reserved (total I)) m w ∧ Ledger D w o := by
  let u := prepareRegs s h g G v o (total I)
  let a := o+3+3*total I
  let d := a+3*total I
  unfold reserved at hb
  have ho : o+storage (total I) ≤ a := by unfold storage a;omega
  have ha : a+3*total I ≤ d := le_rfl
  have hd : d+3*(total I+1) ≤ B := by unfold d a;omega
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=o) rfl (show o ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have h₆ := Expr.slot_ok m 6 (s:=push u a) (x:=total I) rfl (show total I ≤ B by omega)
  have h₀ := Expr.slot_ok m 0 (s:=push u a) (x:=a) rfl (show a ≤ B by omega)
  have hi := lit_ok m u (show 3 ≤ B by omega)
  have hj := lit_ok m (push u a) (show 3 ≤ B by omega)
  have hr := add_ok (add_ok h₄ hi (by omega)) (mul_ok hi h₅ (by omega)) (by omega)
  have hs := add_ok h₀ (mul_ok hj h₆ (by omega)) (by omega)
  obtain ⟨w,hw,hk,hl⟩ := passes_ok s hx hm hc ho ha hd
  rw [prepareTime_eq]
  refine ⟨w,(Cmd.save_ok hr (Cmd.save_ok hs hw)).mono (by omega),?_,hl⟩
  rwa [show reserved (total I) = d+3*(total I+1)-o by unfold reserved d a;omega]

end BSV2.Appendix.Gen.Emit.Grid
