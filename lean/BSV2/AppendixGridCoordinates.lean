import BSV2.AppendixGridPass

/-!
Loop over the e original-ring coordinates. Each completed compact row
is preserved while the next one reuses exactly the same scratch area.
The directions, active packing length and dimensions are dynamic.
-/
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

structure Room (P : Bank.Plan b) (D : Layout I) (B L e o u a R : ℕ) : Prop where
  space : Planes.Space b L B
  rank : e ≤ B
  cap : ∀ j : D.Node, dim D.pairs j.val ≤ P.cap
  cache : P.stop ≤ u
  ledger : o+storage (total I) ≤ u
  rows : u+e*D.V ≤ a
  fits : a+D.V+R ≤ B
  area : ∀ j : D.Node, P.area (dim D.pairs j.val) ≤ R

namespace Room
variable (env : Room P D B L e o u a R)
include env

theorem base : 3 ≤ B := by
  have ho := env.ledger
  have ha := env.rows
  have hd := env.fits
  unfold storage at ho
  omega

theorem inside : Inside P D B L a (a+D.V) R :=
  ⟨env.space,(by decide : 2 ≤ 3).trans env.base,env.cap,
    env.cache.trans ((Nat.le_add_right ..).trans env.rows),le_rfl,env.fits,env.area⟩

theorem row (j : Fin e) : u+j.val*D.V+D.V ≤ a := by
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) _).trans env.rows

end Room

structure Through (P : Bank.Plan b) (D : Layout I) (m : Mem)
    (o u a R : ℕ) (Y : Coding.Cell I e → V b L) (i : ℕ) (w : Mem) : Prop where
  protect : Bank.Protect a (D.V+R) u (i*D.V) m w
  ready : P.ready w
  ledger : Ledger D w o
  outputs : ∀ j : Fin e, j.val < i → Row D false w (u+j.val*D.V) (fun y => Y (y,j))

namespace Through
variable {Y : Coding.Cell I e → V b L}

theorem start (h : P.ready m) (hl : Ledger D m o) :
    Through P D m o u a R Y 0 m :=
  ⟨fun _ _ _ => rfl,h,hl,fun _ he => False.elim (Nat.not_lt_zero _ he)⟩

theorem nextInput (h : Room P D B L e o u a R) (j : Fin e)
    (hw : Through P D m o u a R Y j.val w) (hx : Packed D m u X) :
    Row D false w (u+j.val*D.V) (fun y => X (y,j)) := by
  have he := h.row j
  exact (hx j).transfer fun r hr => hw.protect _ (Or.inl (by omega)) (Or.inr (by omega))

theorem advance {w' : Mem} (env : Room P D B L e o u a R) (j : Fin e) (hw : Through P D m o u a R Y j.val w)
    (hk : Bank.Protect a (a+D.V-a+R) (u+j.val*D.V) D.V w w')
    (hr : P.ready w') (hl : Ledger D w' o)
    (hy : Row D false w' (u+j.val*D.V) (fun y => Y (y,j))) :
    Through P D m o u a R Y (j.val+1) w' := by
  have hj := env.row j
  rw [Nat.add_sub_cancel_left] at hk
  refine ⟨?_,hr,hl,?_⟩
  · intro i hi ht
    rw [Nat.succ_mul] at ht
    rw [hk i hi (by omega),hw.protect i hi (by omega)]
  intro l h
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with e|e
  · obtain rfl := Fin.ext e
    exact hy
  have h₁ : l.val*D.V+D.V ≤ j.val*D.V := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ e
  refine (hw.outputs l e).transfer ?_
  intro i hi
  exact hk _ (by omega) (Or.inl (by omega))

end Through
end BSV2.Appendix.Gen.Emit.Grid
