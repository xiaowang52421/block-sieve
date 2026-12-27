import BSV2.AppendixBankGroup

/-! All component and width tables, with a common register interface.
Registers zero, one and two hold S, ell and the start of the region. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)

def build : Cmd :=
  .save (limitExpr (.reg 1) (.reg 0)) (.save (floorE 0)
    (.save (sizeExpr (.reg 3) (.reg 0)) (listCode D M D.parts)))

def buildTime (n S : ℕ) :=
  8*topWidth (ell n) S+77+listTime D M n S D.parts

theorem build_ok (hc : Checked D M n S t B) (h : Large n S)
    (hb : (n+2)^3 ≤ B) (s m : Mem) :
    ∃ w, Cmd.Runs m (params s t (ell n) S) B (buildTime D M n S) w (build D M) ∧
      Keeps t (area b n S) m w ∧ allSaved D n S t w := by
  let u := params s t (ell n) S
  let a := push u (limit (ell n) S)
  let z := push a (topWidth (ell n) S)
  have hv := room_one hc.cap
  have hl := h.S_le
  have hu := Large.limit_le n S
  have hn := (scale_small hb).2.1
  have hp : 2^(ell n^8) ≤ S := h.padded
  have hx := Expr.slot_ok m 1 (s:=u) (x:=ell n) rfl (show ell n ≤ B by omega)
  have hs := Expr.slot_ok m 0 (s:=u) (x:=S) rfl (show S ≤ B by omega)
  have hN := limit_ok hx hs (by omega)
  have hk := floor_ok m (s:=a) (i:=0) (x:=limit (ell n) S) rfl h.limit_pos (show 2*(limit (ell n) S+2) ≤ B by omega)
  have ht : wordsUsed n S ≤ B := (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans
    ((Nat.le_add_left _ t).trans hc.range)
  have hv' := Expr.slot_ok m 3 (s:=z) (x:=ell n) rfl (show ell n ≤ B by omega)
  have hk' := Expr.slot_ok m 0 (s:=z) (x:=topWidth (ell n) S) rfl (Expr.result_le hk)
  have hw := size_ok hv' hk' ht
  obtain ⟨w,hc',hkeep,hall⟩ := list_ok D M hc s m D.parts
  exact ⟨w,(Cmd.save_ok hN (Cmd.save_ok hk (Cmd.save_ok hw hc'))).mono
    (by unfold buildTime topWidth;omega),hkeep,fun q => hall q (D.complete q)⟩

theorem allSaved.left (h : allSaved D n S t m)
    (hk : Keeps a d m w) (he : t+area b n S ≤ a) : allSaved D n S t w :=
  fun q => Book.left (h q) hk ((alloc _ _ _ q).2.trans he)

theorem allSaved.right (h : allSaved D n S t m)
    (hk : Keeps a d m w) (he : a+d ≤ t) : allSaved D n S t w :=
  fun q => Book.right (h q) hk (he.trans (alloc _ _ _ q).1)

end BSV2.Appendix.Gen.Emit.Bank
