import BSV2.AppendixScaleTransitCode

/-! Each transfer (including clearing selected cells) performs exactly
one store per compact word and preserves every other physical word. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}
variable [NeZero b] {Y : Fin k → Address I × Fin U → V b L}

def put (side erase : Bool) :=
  Cmd.store (addressE side)
    (if erase then broadcast 8 (lit 0) else Expr.load (addressE (!side)))
def move (side erase : Bool) := Cmd.repeatN (reg 6) (put side erase)
def moveTime (k V U : ℕ) := 3+k*(V*U)*38

def Elsewhere (D : Grid.Layout I) (a u k U : ℕ) (side : Bool) (m v : Mem) :=
  ∀ j, (∀ x : Point D k U, j≠addr D a u side x) → v j=m j

variable (hr : Room B (total I) D.V U k r u a)
include hr

theorem put_ok (s : Mem) (side erase : Bool) (hs : Planes.Space b L B) (hb : Back D m r)
    (hy : erase=false → Selected D m a u (!side) Y) (x : Point D k U) :
    ∃ val, Cmd.Runs m (push (regs s U D.V (total I) a u r k L) (pos D x)) B 35
        (write m (addr D a u side x) val) (put side erase) ∧
      Rep ((if erase then 0 else Y) x.1 (x.2.1.val,x.2.2)) val := by
  let g := push (regs s U D.V (total I) a u r k L) (pos D x)
  obtain ⟨hd,hc⟩ := addresses hr s L hb x
  cases erase with
  | true =>
    have cz : Runs m g B 1 (0:ZMod b).val (lit 0) := by
      rw [ZMod.val_zero]
      exact lit_ok m g (Nat.zero_le _)
    have hz := broadcast_ok hs (k:=8) rfl cz
    cases side
    · exact ⟨_,(Cmd.store_ok hc hz).mono (by decide),uniform_rep L 0⟩
    · exact ⟨_,(Cmd.store_ok hd hz).mono (by decide),uniform_rep L 0⟩
  | false =>
    have hrep := hy rfl x
    cases side
    · exact ⟨_,(Cmd.store_ok hc (load_ok hd (hrep.1.le.trans hs.fits))).mono (by decide),hrep⟩
    · exact ⟨_,(Cmd.store_ok hd (load_ok hc (hrep.1.le.trans hs.fits))).mono (by decide),hrep⟩

theorem move_ok (s : Mem) (side erase : Bool) (hs : Planes.Space b L B) (hb : Back D m r)
    (hy : erase=false → Selected D m a u (!side) Y) :
    ∃ w, Cmd.Runs m (regs s U D.V (total I) a u r k L) B (moveTime k D.V U) w
        (move side erase) ∧
      Elsewhere D a u k U side m w ∧ Selected D w a u side (if erase then 0 else Y) := by
  let g := regs s U D.V (total I) a u r k L
  let Z := if erase then 0 else Y
  let Inv := fun i v => Elsewhere D a u k U side m v ∧
    ∀ x : Point D k U, pos D x < i → Rep (Z x.1 (x.2.1.val,x.2.2)) (v (addr D a u side x))
  have init : Inv 0 m := ⟨fun _ _ => rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have step (i : ℕ) (hi : i<k*(D.V*U)) (v : Mem) (hv : Inv i v) :
      ∃ w, Cmd.Runs v (push g i) B 35 w (put side erase) ∧ Inv (i+1) w := by
    obtain ⟨x,rfl⟩ := cover D hi
    have hb' := hb.transfer (w:=v) (fun j hj => hv.1 j (fun z =>
      ne_of_lt (hj.trans_le (after_back hr z side))))
    have hy' : erase=false → Selected D v a u (!side) Y := by
      intro he y
      rw [hv.1 _ (fun z => (apart hr z y side).symm)]
      exact hy he y
    obtain ⟨val,hval,hrep⟩ := put_ok hr s side erase hs hb' hy' x
    refine ⟨_,hval,fun j hj => ?_,fun y hy => ?_⟩
    · simpa only [write,ite_eq_right (hj x)] using hv.1 j hj
    rcases eq_or_ne y x with h|h
    · subst y
      rw [write,ite_eq_left rfl]
      exact hrep
    have hne : addr D a u side y ≠ addr D a u side x := fun e => h (addr_inj D a u side e)
    have hp : pos D y≠pos D x := by
      intro e
      apply h
      apply addr_inj D a u false
      change u+pos D y=u+pos D x
      rw [e]
    rw [write,ite_eq_right hne]
    exact hv.2 y (by omega)
  have hn := slot_ok m 6 (s:=g) (x:=k*(D.V*U)) rfl
    (show k*(D.V*U)≤B by have := hr.localEnd;have := hr.denseEnd;omega)
  obtain ⟨w,hw,hk,hout⟩ := Cmd.repeat_const hn Inv init step
  exact ⟨w,hw.mono (by unfold moveTime;omega),hk,fun x => hout x (pos_lt x)⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
