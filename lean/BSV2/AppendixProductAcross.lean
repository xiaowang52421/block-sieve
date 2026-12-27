import BSV2.AppendixProductSheets

/-! One loop for projections and one loop for the opposite lifts.
No row of the output is copied into a separate workspace. -/
namespace BSV2.Appendix.Product.Machine.Freq
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


def gridRegs (s : Mem) (L Q U a d p h : ℕ) := frame s [L,Q,U,a,d,p,h]
def shortStride := reg 3
def doubleStride := op .mul (lit 2) shortStride
def rowAt (k : ℕ) (stride : Expr) := op .add (reg k) (op .mul (reg 0) stride)
def rowArgs (x y : Expr) := [reg 1,reg 3,reg 4,reg 5,rowAt 6 x,rowAt 7 y]
def reduceRows (b l : ℕ) := Cmd.repeatN (reg 1)
  (.call (rowArgs doubleStride shortStride) (descendCode b l))
def liftRows (b l : ℕ) := Cmd.repeatN (reg 1)
  (.call (rowArgs shortStride doubleStride) (ascendCode b l))

def gridTime (b Q U : ℕ) := 3+Q*(22+reduceTime b U+3)
def gridSize (Q U : ℕ) := Q*(2*U)+reduceSize U

theorem row_args (s m : Mem) (hi : i<Q) (hq : Q≤B) (hl : L≤B)
    (ha : a≤B) (hd : d≤B) (hu : 2*U≤B) (hb : 2≤B) (hp : p+Q*(2*U)≤B)
    (hh : h+Q*(2*U)≤B) :
    let g := push (gridRegs s L Q U a d p h) i
    Args m g B 22 [L,U,a,d,p+i*(2*U),h+i*U] (rowArgs doubleStride shortStride) ∧
      Args m g B 22 [L,U,a,d,p+i*U,h+i*(2*U)] (rowArgs shortStride doubleStride) := by
  let g := push (gridRegs s L Q U a d p h) i
  have h₀ := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  have h₁ := slot_ok m 1 (s:=g) (x:=L) rfl hl
  have h₃ := slot_ok m 3 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₄ := slot_ok m 4 (s:=g) (x:=a) rfl ha
  have h₅ := slot_ok m 5 (s:=g) (x:=d) rfl hd
  have h₆ := slot_ok m 6 (s:=g) (x:=p) rfl (show p≤B by omega)
  have h₇ := slot_ok m 7 (s:=g) (x:=h) rfl (show h≤B by omega)
  have h₂ := mul_ok (lit_ok m g hb) h₃ hu
  have hr := Nat.mul_le_mul_right (2*U) hi.le
  have hr' : i*U ≤ i*(2*U) := Nat.mul_le_mul_left _ (by omega)
  have hs := mul_ok h₀ h₃ (by omega)
  have ht := mul_ok h₀ h₂ (by omega)
  exact ⟨.cons h₁ (.cons h₃ (.cons h₄ (.cons h₅ (.cons (add_ok h₆ ht (by omega))
    (.cons (add_ok h₇ hs (by omega)) .nil))))),
    .cons h₁ (.cons h₃ (.cons h₄ (.cons h₅ (.cons (add_ok h₆ hs (by omega))
    (.cons (add_ok h₇ ht (by omega)) .nil)))))⟩

structure RowsFit (b L B l Q U a d p h : ℕ) : Prop where
  fit : Fit b L B l U
  inverse : a+U≤h
  front : d+U≤h
  first : p+Q*U≤h
  room : h+gridSize Q U≤B

namespace RowsFit
variable (env : RowsFit b L B l Q U a d p h)
include env

theorem limits : h+Q*(2*U)+reduceSize U≤B ∧ Q≤B ∧ 2*U≤B ∧ 2≤B := by
  have hh := env.room
  unfold gridSize at hh
  have := env.fit.arithmetic
  have := Nat.le_mul_of_pos_right Q (show 0<2*U by have := env.fit.order;omega)
  omega

theorem calls [NeZero b] (s m : Mem) (hi : i<Q) :
    let g := push (gridRegs s L Q U a d p h) i
    Args m g B 22 [L,U,a,d,p+i*(2*U),h+i*U] (rowArgs doubleStride shortStride) ∧
      Args m g B 22 [L,U,a,d,p+i*U,h+i*(2*U)] (rowArgs shortStride doubleStride) := by
  obtain ⟨hh,hq,hu,hb⟩ := env.limits
  have := env.inverse
  have := env.front
  have := env.first
  exact row_args s m hi hq env.fit.space.lanes (by omega) (by omega) hu hb (by omega) (by omega)

end RowsFit

end BSV2.Appendix.Product.Machine.Freq
