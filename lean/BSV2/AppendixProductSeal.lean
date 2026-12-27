import BSV2.AppendixProductReverse

/-! The final stream of a merge reads at most two actual words for
each of the q*(2*u) outputs. The scale is a single residue. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}
variable {ξ : ZMod b}

def pickHere (b : ℕ) := pickE b 4 (reg 10) (reg 11) (reg 6) (reg 7) (reg 1)
def indexQ := op .div (reg 0) (reg 8)
def indexD := op .mod (reg 0) (reg 8)
def sealE (b : ℕ) := addE b 4 (pickHere b indexQ indexD)
  (branch indexQ (pickHere b (op .sub indexQ (lit 1)) (op .add indexD (reg 8))) (zeroE 4))
def finishRows (b : ℕ) := paint 8 1 5 (sealE b)
def sealRegs (s : Mem) (L q n c w u z a d : ℕ) := frame s [L,q,n,c,w,2*u,z,a,d]

structure Sealing (b L B q u n c w a d : ℕ) : Prop where
  space : Space b L B
  rows : 0<q
  order : 0<u
  width : 0<w
  rank : w≤c
  narrow : c<n
  twice : 2*n≤B
  input : a+q*n*c≤B
  output : d+q*(2*u)≤B
  separate : Apart a (q*n*c) d (q*(2*u))

namespace Sealing
variable [NeZero b] (env : Sealing b L B q u n c w a d)
include env

theorem sealE_ok (s : Mem) (hx : Stored m a (q*n) c X) (hi : i<q) (hj : j<2*u) :
    let g := sealRegs s L q n c w u ξ.val a d
    Gets m (pixel g q (2*u) i j) B (102+3*mixCost b)
      (collapse n c w (reverseRows n (fun _ => ξ) X i) j) (sealE b) := by
  let g := pixel (sealRegs s L q n c w u ξ.val a d) q (2*u) i j
  have h₀ := env.width
  have h₁ := env.rank
  have h₂ := env.narrow
  have h₃ := env.twice
  have h₄ := env.input
  have h₅ := env.output
  have h₆ := Nat.le_mul_of_pos_left (2*u) env.rows
  have h₇ := Nat.le_mul_of_pos_right q (show 0<2*u by have := env.order;omega)
  have hj' := slot_ok m 0 (s:=g) (x:=j) rfl (show j≤B by omega)
  have hi' := slot_ok m 1 (s:=g) (x:=i) rfl (show i≤B by omega)
  have hn := slot_ok m 6 (s:=g) (x:=n) rfl (show n≤B by omega)
  have hc := slot_ok m 7 (s:=g) (x:=c) rfl (show c≤B by omega)
  have hw := slot_ok m 8 (s:=g) (x:=w) rfl (show w≤B by omega)
  have hv := slot_ok m 10 (s:=g) (x:=ξ.val) rfl ((ZMod.val_lt ξ).le.trans env.space.base)
  have ha := slot_ok m 11 (s:=g) (x:=a) rfl (show a≤B by omega)
  have hq := div_ok hj' hw h₀
  have hd := mod_ok hj' hw h₀
  have hq' := sub_ok hq (lit_ok m g (show 1≤B by omega))
  have hd' := add_ok hd hw (by have := Nat.mod_lt j h₀;omega)
  have h₈ := pick_ok env.space (k:=4) (s:=g) rfl hx h₄ (by omega) (by omega) hv ha hn hc hi' hq hd hi
  have h₉ := pick_ok env.space (k:=4) (s:=g) rfl hx h₄ (by omega) (by omega) hv ha hn hc hi' hq' hd' hi
  dsimp only [collapse]
  split
  next he =>
    exact (addE_ok env.space (k:=4) rfl h₈ (Gets.yes hq he.ne' h₉ _)).mono (by omega)
  next he =>
    rw [Nat.eq_zero_of_not_pos he] at hq
    exact (addE_ok env.space (k:=4) rfl h₈ (Gets.no hq _
      (zeroE_ok env.space (k:=4) (s:=g) rfl m))).mono (by omega)

theorem seal_ok (s : Mem) (ξ : ZMod b) (hx : Stored m a (q*n) c X) :
    ∃ v, Cmd.Runs m (sealRegs s L q n c w u ξ.val a d) B (7+q*(2*u)*(117+3*mixCost b)) v (finishRows b) ∧
      Keeps d (q*(2*u)) m v ∧ Stored v d q (2*u)
        (fun i => collapse n c w (reverseRows n (fun _ => ξ) X i)) := by
  let g := sealRegs s L q n c w u ξ.val a d
  have ht := env.order
  have hq := Nat.le_mul_of_pos_left (2*u) env.rows
  have hd := env.output
  rw [show 117+3*mixCost b=102+3*mixCost b+15 by omega]
  exact paint_ok (s:=g) (q:=q) (c:=2*u) (a:=d) (d:=8) (r:=1) (h:=5)
    (t:=102+3*mixCost b) rfl rfl rfl hd (by omega) (by omega)
    (fun _ hi _ hj v hv => env.sealE_ok s (hx.transfer hv env.separate) hi hj)

end Sealing

end BSV2.Appendix.Product.Machine
