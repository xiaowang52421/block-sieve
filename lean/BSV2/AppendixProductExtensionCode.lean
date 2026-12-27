import BSV2.AppendixProductCoordinates

/-! A single switch drives both the ordinary and transposed scalar
actions of an extension element. Polynomials are stored separately
from the two input vectors. -/
namespace BSV2.Appendix.Product.Machine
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

def extRegs (s : Mem) (L U a d p t h : ℕ) (rev : Bool) :=
  frame s [L,U,a,d,p,t,h,rev.toNat]
def upperAt := op .add (reg 6) (op .mul (lit 2) (reg 1))
def extForward (b l : ℕ) := Cmd.seq
  (.call [reg 0,lit 1,reg 1,reg 4,reg 5,reg 6] (multiply b l))
  (.call [reg 0,reg 1,reg 2,reg 3,reg 6,upperAt] (descendCode b l))
def extBackward (b l : ℕ) := Cmd.seq
  (.call [reg 0,reg 1,reg 2,reg 3,reg 5,reg 6] (ascendCode b l))
  (.call [reg 0,reg 1,reg 4,reg 6,upperAt] (adjointCode b l))
def extension (b l : ℕ) := Cmd.seq
  (.branch (reg 7) (extBackward b l) (extForward b l))
  (.call [reg 1,upperAt,reg 6] copyCode)

noncomputable def extensionResult (P : Polynomial (ZMod b)) (rev : Bool)
    (x y : Fin U → V b L) :=
  if rev then extendBack L P U x y else extendMul L P U x y

def extSize (U : ℕ) := 6*U+36*U^2
def extBase (b U : ℕ) :=
  28+reduceTime b U+adjointTime b U+coefficient b*U*(bits U)^32
def extTime (b U : ℕ) := extBase b U+15+11*U

structure Cell (b L B l U a d p t h : ℕ) : Prop where
  fit : Fit b L B l (2*U)
  inverse : a+U≤h
  front : d+U≤h
  first : p+U≤h
  second : t+U≤h
  room : h+extSize U≤B

namespace Cell
variable (env : Cell b L B l U a d p t h)
include env

theorem order : 0<U := by have := env.fit.order;omega

theorem rank : Fit b L B l U := env.fit.shrink env.order (by omega)

theorem places : h+2*U+reduceSize U≤B ∧ h+2*U+adjointSize U≤B ∧ h+3*U≤B ∧
    h+9*U^2≤B ∧ h+2*U+reduceSize U≤h+extSize U ∧ h+2*U+adjointSize U≤h+extSize U := by
  have := env.room
  unfold reduceSize pairSize adjointSize extSize at *
  rw [mul_pow]
  omega

theorem slots [NeZero b] (s m : Mem) (rev : Bool) :
    let g := extRegs s L U a d p t h rev
    Runs m g B 1 L (reg 0) ∧ Runs m g B 1 U (reg 1) ∧
      Runs m g B 1 a (reg 2) ∧ Runs m g B 1 d (reg 3) ∧
      Runs m g B 1 p (reg 4) ∧ Runs m g B 1 t (reg 5) ∧
      Runs m g B 1 h (reg 6) ∧ Runs m g B 1 rev.toNat (reg 7) ∧
      Runs m g B 5 (h+2*U) upperAt ∧ Runs m g B 1 1 (lit 1) := by
  let g := extRegs s L U a d p t h rev
  have h₀ := env.order
  have h₁ := env.places.2.2.1
  have h₂ := env.inverse
  have h₃ := env.front
  have h₄ := env.first
  have h₅ := env.second
  have hu := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have hh := slot_ok m 6 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hr : rev.toNat≤B := by cases rev <;> simp;omega
  exact ⟨slot_ok m 0 (x:=L) rfl env.fit.space.lanes,hu,slot_ok m 2 (x:=a) rfl (by omega),
    slot_ok m 3 (x:=d) rfl (by omega),slot_ok m 4 (x:=p) rfl (by omega),
    slot_ok m 5 (x:=t) rfl (by omega),hh,slot_ok m 7 rfl hr,
    add_ok hh (mul_ok (lit_ok m g (show 2≤B by omega)) hu (by omega)) (by omega),
    lit_ok m g (by omega)⟩

end Cell

end BSV2.Appendix.Product.Machine
