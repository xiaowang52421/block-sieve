import BSV2.AppendixProductWaves

/-! Both directions start by writing the first sheet. Descent packs
consecutive coefficients, ascent folds the actual child products. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}

def expandE := branch (op .lt (reg 0) (reg 9))
  (padded 4 (reg 10) (reg 8) (op .div (reg 1) (reg 6))
    (op .add (reg 0) (op .mul (reg 9) (op .mod (reg 1) (reg 6))))) (zeroE 4)
def extendInput := paint 7 1 3 expandE
def foldInput (b : ℕ) := paint 5 1 3
  (reduceE b 4 (reg 8) (reg 6) (reg 7) (reg 1) (reg 0))

namespace Layers
variable (env : Layers b L B q n c l k a)
include env

theorem head_bound : a+q*n*c≤B := by
  have := (sheet_mono a (q*n*c) (show 1≤k+1 by omega)).trans env.output
  rwa [sheet,one_mul] at this

theorem width_bound (hw : w≤c) : w*n≤B :=
  (Nat.mul_le_mul hw env.bound.2.2.2.1).trans
    ((Nat.mul_comm ..).le.trans env.bound.2.2.2.2.2)

theorem expand_ok [NeZero b] (s : Mem) (hx : Stored m d q u X)
    (hu : 0<u) (hw : w≤c) (hd : d+q*u≤B) (hs : Apart d (q*u) a (q*n*c)) :
    ∃ v, Cmd.Runs m (frame s [L,q*n,n,c,u,w,d,a]) B (7+q*n*c*57) v extendInput ∧
      Keeps a (q*n*c) m v ∧ Stored v a (q*n) c (expand u w n X) := by
  let g := frame s [L,q*n,n,c,u,w,d,a]
  obtain ⟨hp,_,_,hn,hq,hM⟩ := env.bound
  have h₀ := env.narrow
  have h₁ := Nat.le_mul_of_pos_left u env.rows
  refine paint_ok (s:=g) (q:=q*n) (c:=c) (a:=a) (d:=7) (r:=1) (h:=3) (t:=42)
    rfl rfl rfl env.head_bound env.rank (by omega) ?_
  intro i hi j hj v hv
  let r := pixel g (q*n) c i j
  have he := slot_ok v 0 (s:=r) (x:=j) rfl (show j≤B by omega)
  have hf := slot_ok v 9 (s:=r) (x:=w) rfl (show w≤B by omega)
  have ht := lt_ok he hf (by omega)
  unfold expand
  split
  next hj' =>
    rw [ite_eq_left hj'] at ht
    have hi' := slot_ok v 1 (s:=r) (x:=i) rfl (show i≤B by omega)
    have hi₁ := slot_ok v 6 (s:=r) (x:=n) rfl (show n≤B by omega)
    have hi₂ := slot_ok v 8 (s:=r) (x:=u) rfl (show u≤B by omega)
    have hi₃ := slot_ok v 10 (s:=r) (x:=d) rfl (show d≤B by omega)
    have hb := (residue_lt hj' (Nat.mod_lt i hp)).le.trans (env.width_bound hw)
    have hj₁ := add_ok he (mul_ok hf (mod_ok hi' hi₁ hp) (by omega)) hb
    have hj₂ := padded_ok env.space (k:=4) rfl (hx.transfer hv hs) hd hi₃ hi₂
      (div_ok hi' hi₁ hp) hj₁ ((Nat.div_lt_iff_lt_mul hp).mpr hi)
    exact (Gets.yes ht one_ne_zero hj₂ _).mono (by omega)
  next hj' =>
    rw [ite_eq_right hj'] at ht
    exact (Gets.no ht _ (zeroE_ok env.space (k:=4) (s:=r) rfl v)).mono (by omega)

theorem fold_ok [NeZero b] (s : Mem) (hx : Stored m d (q*n) (2*c) X)
    (hd : d+q*n*(2*c)≤B) (hs : Apart d (q*n*(2*c)) a (q*n*c)) :
    ∃ v, Cmd.Runs m (frame s [L,q*n,n,c,d,a]) B (7+q*n*c*(147+3*mixCost b)) v (foldInput b) ∧
      Keeps a (q*n*c) m v ∧ Stored v a (q*n) c (cyclic n c X) := by
  let g := frame s [L,q*n,n,c,d,a]
  obtain ⟨_,_,_,hn,hq,hM⟩ := env.bound
  have h₀ := env.narrow
  have h₁ := env.triple
  have he : 147+3*mixCost b=132+3*mixCost b+15 := by omega
  rw [he]
  refine paint_ok (s:=g) (q:=q*n) (c:=c) (a:=a) (d:=5) (r:=1) (h:=3) (t:=132+3*mixCost b)
    rfl rfl rfl env.head_bound env.rank (by omega) ?_
  intro i hi j hj v hv
  let r := pixel g (q*n) c i j
  exact reduce_ok env.space (s:=r) (k:=4) rfl (hx.transfer hv hs) hd (by omega)
    (slot_ok v 8 (x:=d) rfl (by omega)) (slot_ok v 6 (x:=n) rfl (by omega))
    (slot_ok v 7 (x:=c) rfl (by omega)) (slot_ok v 1 (x:=i) rfl (by omega))
    (slot_ok v 0 (x:=j) rfl (by omega)) hi hj h₀

end Layers

end BSV2.Appendix.Product.Machine
