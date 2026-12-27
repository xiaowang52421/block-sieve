import BSV2.AppendixProductSlideRun

/-! Both stages share the same base addresses. For span N = 2UQ
their retained output starts at h+4N. -/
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


abbrev span (Q U : ℕ) := 2*U*Q
def stageRegs (s : Mem) (L Q U a d p t h : ℕ) := frame s [L,Q,U,a,d,p,t,h]
def spanE := op .mul (op .mul (lit 2) (reg 2)) (reg 1)
def zone (k : ℕ) := op .add (reg 8) (op .mul (lit k) (reg 0))
def zoneOne := op .add (reg 8) (reg 0)
def twoRows := op .mul (lit 2) (reg 2)
def firstCall := Cmd.call [reg 1,reg 2,reg 3,reg 6,reg 8] insertCode
def forwardBody (b l : ℕ) := Cmd.seq firstCall
  (.seq (.call [reg 1,reg 2,reg 3,reg 7,zoneOne] insertCode)
    (.seq (.call [reg 1,lit 1,reg 0,reg 8,zoneOne,zone 2] (multiply b l))
      (.call [reg 1,twoRows,reg 3,reg 4,reg 5,zone 2,zone 4] (reduceRows b l))))
def reverseBody (b l : ℕ) := Cmd.seq firstCall
  (.seq (.call [reg 1,twoRows,reg 3,reg 4,reg 5,reg 7,zoneOne] (liftRows b l))
    (.seq (.call [reg 1,reg 0,reg 8,zoneOne,zone 3] (adjointCode b l))
      (.call [reg 1,reg 2,reg 3,zone 3,zone 4] extractCode)))
def forwardCode (b l : ℕ) := Cmd.save spanE (forwardBody b l)
def reverseCode (b l : ℕ) := Cmd.save spanE (reverseBody b l)

def stageSize (Q U : ℕ) := 6*span Q U+36*(span Q U)^2+reduceSize U
def stageTime (b Q U : ℕ) :=
  80+2*insertTime Q U+extractTime Q U+gridTime b (2*Q) U+
    adjointTime b (span Q U)+coefficient b*span Q U*(bits (span Q U))^32

structure Blocks (b L B l Q U a d p t h : ℕ) : Prop where
  fit : Fit b L B l (2*span Q U)
  inverse : a+U≤h
  front : d+U≤h
  first : p+Q*U≤h
  second : t+Q*U≤h
  room : h+stageSize Q U≤B

theorem span_eq : span Q U=2*(Q*U) := by unfold span;ring

theorem grid_eq : gridSize (2*Q) U=2*span Q U+reduceSize U := by
  unfold gridSize span
  ring

theorem span_pos (hq : 0<Q) (hu : 0<U) : 0<span Q U := by
  unfold span
  exact Nat.mul_pos (by omega) hq

namespace Blocks
variable (env : Blocks b L B l Q U a d p t h)
include env

theorem pos : 0<Q ∧ 0<U ∧ 0<span Q U := by
  have hf := env.fit.order
  have hn : 0<span Q U := by omega
  have h₁ := Nat.pos_of_mul_pos_right hn
  have h₂ := Nat.pos_of_mul_pos_left hn
  exact ⟨h₂,by omega,hn⟩

theorem short : Fit b L B l (span Q U) := env.fit.shrink env.pos.2.2 (by omega)

theorem rank : Fit b L B l U :=
  env.short.shrink env.pos.2.1 ((Nat.le_mul_of_pos_right _ env.pos.1).trans'
    (by omega : U≤2*U))

theorem ranges : h+6*span Q U≤B ∧ h+2*span Q U+9*(span Q U)^2≤B ∧
    h+4*span Q U+gridSize (2*Q) U≤B ∧ h+3*span Q U+adjointSize (span Q U)≤B := by
  have hh := env.room
  unfold stageSize at hh
  rw [grid_eq,adjointSize,mul_pow 2 (span Q U)]
  omega

end Blocks

end BSV2.Appendix.Product.Machine.Freq
