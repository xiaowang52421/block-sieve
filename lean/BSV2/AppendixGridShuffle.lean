import BSV2.AppendixGridRows

/-! One indirect permutation read per active word. The two directions
use exactly the same stored map, first by scattering into a separate
interval and then by gathering back from it. -/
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

def permRegs (s : Mem) (V o a d : ℕ) := frame s [V,routeAt o,a,d]
def indirect (p : Bool) := if p then indexE 2 (reg 0) else reg 0
def shuffled (p : Bool) (r : ℕ) := op .add (reg r) (indirect p)
def permStep (p : Bool) : Cmd :=
  .store (shuffled (!p) 4) (Expr.load (shuffled p 3))
def permute (p : Bool) := Cmd.repeatN (reg 0) (permStep p)
def permTime (V : ℕ) := 3+V*17

theorem relative_ok (hp : Ledger D m o) (he : o+storage (total I) ≤ B)
    (s : Mem) (a d : ℕ) (p : Bool) (x : D.Site) :
    Runs m (push (permRegs s D.V o a d) (D.index x).val) B 4
      (order D p x).val (indirect p) := by
  let u := push (permRegs s D.V o a d) (D.index x).val
  have hl := D.size_le
  have hi : (D.index x).val < D.V := (D.index x).isLt
  have hr := (D.pack x).isLt
  unfold storage at he
  have hz := Expr.slot_ok m 0 (s:=u) (x:=(D.index x).val) rfl
    (show (D.index x).val ≤ B by omega)
  cases p with
  | false => exact hz.mono (by decide)
  | true =>
    have h₂ := Expr.slot_ok m 2 (s:=u) (x:=routeAt o) rfl
      (show routeAt o ≤ B by unfold routeAt;omega)
    have hx := add_ok h₂ hz (by unfold routeAt;omega)
    exact Expr.read_ok hx (hp.route x) (by omega)

theorem permStep_ok (s : Mem) (p : Bool) (hp : Ledger D m o)
    (hs : Planes.Space b L B) (he : o+storage (total I) ≤ B) (ha : a+D.V ≤ B)
    (hd : d+D.V ≤ B) (hr : Row D p m a z) (x : D.Site) :
    ∃ val, Cmd.Runs m (push (permRegs s D.V o a d) (D.index x).val) B 14
        (RAM.write m (d+(order D (!p) x).val) val) (permStep p) ∧ Rep (z x.val) val := by
  let u := push (permRegs s D.V o a d) (D.index x).val
  have h₁ := Expr.slot_ok m 3 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₂ := Expr.slot_ok m 4 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have hi := add_ok h₁ (relative_ok hp he s a d p x)
    ((Nat.add_le_add_left (Fin.isLt _).le _).trans ha)
  have hj := add_ok h₂ (relative_ok hp he s a d (!p) x)
    ((Nat.add_le_add_left (Fin.isLt _).le _).trans hd)
  exact ⟨_,Cmd.store_ok hj (load_ok hi ((hr x).1.le.trans hs.fits)),hr x⟩

theorem permute_ok (s : Mem) (p : Bool) (hp : Ledger D m o) (hs : Planes.Space b L B)
    (he : o+storage (total I) ≤ d) (ha : a+D.V ≤ B) (hd : d+D.V ≤ B)
    (hsep : a+D.V ≤ d ∨ d+D.V ≤ a) (hr : Row D p m a z) :
    ∃ w, Cmd.Runs m (permRegs s D.V o a d) B (permTime D.V) w (permute p) ∧
      Keeps d D.V m w ∧ Row D (!p) w d z := by
  let u := permRegs s D.V o a d
  let Inv (i : ℕ) (w : Mem) := Keeps d D.V m w ∧
    ∀ x : D.Site, (D.index x).val < i →
      Rep (z x.val) (w (d+(order D (!p) x).val))
  have hz : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have step (i : ℕ) (hi : i<D.V) (w : Mem) (hw : Inv i w) :
      ∃ w', Cmd.Runs w (push u i) B 14 w' (permStep p) ∧ Inv (i+1) w' := by
    obtain ⟨x,hx⟩ := D.index_bijective.2 ⟨i,hi⟩
    have he' : (D.index x).val=i := congrArg Fin.val hx
    subst i
    have hl := hp.left hw.1 he
    have hr' := hr.transfer (w:=w) (fun j hj => hw.1 _ (by omega))
    obtain ⟨val,hv,hrep⟩ := permStep_ok s p hl hs (he.trans (by omega)) ha hd hr' x
    have hi' := (order D (!p) x).isLt
    refine ⟨_,hv,⟨fun j hj => ?_,fun y hy => ?_⟩⟩
    · rw [RAM.write,ite_eq_right (by omega),hw.1 _ hj]
    rcases eq_or_ne y x with h|h
    · subst y
      rw [RAM.write,ite_eq_left rfl]
      exact hrep
    have h₁ : (D.index y).val ≠ (D.index x).val :=
      fun e => h (D.index_bijective.1 (Fin.ext e))
    have h₂ : (order D (!p) y).val ≠ (order D (!p) x).val :=
      fun e => h (order_injective D (!p) (Fin.ext e))
    rw [RAM.write,ite_eq_right (by omega)]
    exact hw.2 _ (by omega)
  have hn := Expr.slot_ok m 0 (s:=u) (x:=D.V) rfl ((Nat.le_add_left ..).trans hd)
  obtain ⟨w,hw,hk,hx⟩ := Cmd.repeat_const hn Inv hz step
  exact ⟨w,hw.mono (by unfold permTime;omega),hk,fun x => hx x (Fin.isLt _)⟩

end BSV2.Appendix.Gen.Emit.Grid
