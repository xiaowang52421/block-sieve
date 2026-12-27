import BSV2.AppendixGridRunCode

/-! Exact paired tensor replay for every retained address and every
lane, in either direction. The ledger and the gate cache remain usable.
Every unrequested interval, including gaps, is left unchanged. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}

theorem loop_ok [NeZero b] (env : Room P D B L e o u a R) (hp : P.Sound)
    (s : Mem) (p : Bool) (hr : P.ready m) (hl : Ledger D m o)
    (A : PowerVec (ZMod b) E e) (hx : Packed D m u X) :
    ∃ w, Cmd.Runs m (loopRegs s e L P.base o u a (total I) D.V D.M p)
        B (loopTime P D e) w (loop P.driver) ∧
      Bank.Protect a (D.V+R) u (e*D.V) m w ∧ P.ready w ∧ Ledger D w o ∧
      Packed D w u (action D.pairs A p X) := by
  let f := loopRegs s e L P.base o u a (total I) D.V D.M p
  let Y := action D.pairs A p X
  let Inv := Through P D m o u a R Y
  have init : Inv 0 m := Through.start hr hl
  have step (i : ℕ) (hi : i<e) (v : Mem) (hv : Inv i v) :
      ∃ w, Cmd.Runs v (push f i) B (38+passTime P D) w (.call rowArgs (pass P.driver)) ∧
        Inv (i+1) w := by
    let j : Fin e := ⟨i,hi⟩
    have he := Through.nextInput env j hv hx
    have ho := env.ledger.trans (Nat.le_add_right u (j.val*D.V))
    have ht := env.cache.trans (Nat.le_add_right u (j.val*D.V))
    obtain ⟨w,hw,hk,hr',hl',hy⟩ := pass_ok env.inside hp (push f i) p hv.ledger
      ho ht (env.row j) hv.ready A X j he
    exact ⟨w,Cmd.call_ok (rowArgs_ok env hp s v p j) hw,
      Through.advance env j hv hk hr' hl' hy⟩
  have hn := Expr.slot_ok m 4 (s:=f) (x:=e) rfl env.rank
  obtain ⟨w,hw,hp'⟩ := Cmd.repeat_const hn Inv init step
  exact ⟨w,hw.mono (by unfold loopTime;exact le_of_eq (by ring)),hp'.protect,hp'.ready,
    hp'.ledger,fun j => hp'.outputs j j.isLt⟩

theorem execute_ok [NeZero b] (env : Room P D B L e o u a R) (hp : P.Sound)
    (s : Mem) (p : Bool) (hr : P.ready m) (hl : Ledger D m o)
    (A : PowerVec (ZMod b) E e) (hx : Packed D m u X) :
    ∃ w, Cmd.Runs m (runRegs s e L P.base o u a p) B (duration P D e) w (execute P.driver) ∧
      Bank.Protect a (D.V+R) u (e*D.V) m w ∧ P.ready w ∧ Ledger D w o ∧
      Packed D w u (action D.pairs A p X) := by
  let f := runRegs s e L P.base o u a p
  let f₁ := push f (total I)
  let f₂ := push f₁ D.V
  let f₃ := push f₂ D.M
  have ho := env.ledger
  have ha := env.rows
  have hd := env.fits
  have hM := D.blocks_le
  unfold storage at ho
  have h₀ := Expr.slot_ok m 3 (s:=f) (x:=o) rfl (show o ≤ B by omega)
  have h₁ := Expr.slot_ok m 4 (s:=f₁) (x:=o) rfl (show o ≤ B by omega)
  have h₂ := Expr.slot_ok m 5 (s:=f₂) (x:=o) rfl (show o ≤ B by omega)
  have h₃ := Expr.slot_ok m 8 (s:=f₃) (x:=a) rfl (show a ≤ B by omega)
  have h₄ := Expr.slot_ok m 1 (s:=f₃) (x:=D.V) rfl (show D.V ≤ B by omega)
  have hn := Expr.read_ok h₀ hl.full (by omega)
  have hv := Expr.read_ok (add_ok h₁ (lit_ok m f₁ (show 1 ≤ B by omega)) (by omega))
    hl.volume (by omega)
  have hc := Expr.read_ok (add_ok h₂ (lit_ok m f₂ (show 2 ≤ B by omega)) (by omega))
    hl.blocks (by omega)
  have he := add_ok h₃ h₄ (by omega)
  obtain ⟨w,hw,hk,hv',hl',hy⟩ := loop_ok env hp s p hr hl A hx
  exact ⟨w,(Cmd.save_ok hn (Cmd.save_ok hv (Cmd.save_ok hc (Cmd.save_ok he hw)))).mono
    (by unfold duration;omega),hk,hv',hl',hy⟩

end BSV2.Appendix.Gen.Emit.Grid
