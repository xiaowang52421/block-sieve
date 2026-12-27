import BSV2.AppendixProductFrequencyReverse

/-! The complete local-frequency command. All four arrays, including
the varying weights, are genuinely packed across the frequency lanes. -/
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


def regs (s : Mem) (L Q U a d p t w h : ℕ) := frame s [L,Q,U,a,d,p,t,w,h]
def atZone (k : ℕ) := op .add (reg 9) (op .mul (lit k) (reg 0))
def kernel (b l : ℕ) := Cmd.save spanE
  (.seq (.call [reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 9] (forwardCode b l))
    (.seq (.call [reg 1,twoRows,reg 3,reg 4,reg 5,atZone 4,reg 8,atZone 5] (reverseCode b l))
      (.call [op .mul (reg 2) (reg 3),atZone 13,reg 9] copyCode)))

def space (Q U : ℕ) := 5*span Q U+stageSize (2*Q) U
def ticks (b Q U : ℕ) := 63+stageTime b Q U+stageTime b (2*Q) U+11*(Q*U)

structure KernelFit (b L B l Q U a d p t w h : ℕ) : Prop extends Blocks b L B l Q U a d p t h where
  long : Fit b L B l (2*span (2*Q) U)
  weight : w+2*(2*Q)*U≤h
  total : h+space Q U≤B

theorem double_span : span (2*Q) U=2*span Q U := by unfold span;ring

theorem space_eq : space Q U=17*span Q U+144*(span Q U)^2+reduceSize U := by
  unfold space stageSize
  rw [double_span]
  ring

namespace KernelFit
variable (env : KernelFit b L B l Q U a d p t w h)
include env

theorem offset : h+17*span Q U≤B := by
  have := env.total
  rw [space_eq] at this
  omega

theorem upper : Blocks b L B l (2*Q) U a d (h+4*span Q U) w (h+5*span Q U) := by
  have ha := env.inverse
  have hd := env.front
  have hw := env.weight
  have hh := env.total
  have he : 2*Q*U=span Q U := by unfold span;ring
  have he' : 2*(2*Q)*U=2*(2*Q*U) := by ring
  unfold space at hh
  exact ⟨env.long,by omega,by omega,by omega,by omega,by omega⟩

theorem base (s m : Mem) :
    Runs m (regs s L Q U a d p t w h) B 5 (span Q U) spanE := by
  let g := regs s L Q U a d p t w h
  obtain ⟨hq,hu,h₄⟩ := env.toBlocks.variable_bounds
  have hh := env.offset
  have c₁ := slot_ok m 1 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=U) rfl (show U≤B by omega)
  exact mul_ok (mul_ok (lit_ok m g (show 2≤B by omega)) c₂ hu)
    c₁ (show span Q U≤B by omega)

theorem activation [NeZero b] (s m : Mem) :
    Ports m (push (regs s L Q U a d p t w h) (span Q U)) B L Q U a d p t w := by
  let g := push (regs s L Q U a d p t w h) (span Q U)
  obtain ⟨hq,hu,h₄⟩ := env.toBlocks.variable_bounds
  have hh := env.offset
  have ha := env.inverse
  have hd := env.front
  have hp := env.first
  have ht := env.second
  have hw := env.weight
  have c₀ := slot_ok m 0 (s:=g) (x:=span Q U) rfl (show span Q U≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have c₈ := slot_ok m 8 (s:=g) (x:=w) rfl (show w≤B by omega)
  exact ⟨c₀,slot_ok m 1 rfl env.fit.space.lanes,c₂,slot_ok m 3 (x:=U) rfl (by omega),
    slot_ok m 4 (x:=a) rfl (by omega),slot_ok m 5 (x:=d) rfl (by omega),
    slot_ok m 6 (x:=p) rfl (by omega),slot_ok m 7 (x:=t) rfl (by omega),c₈,
    add_ok c₈ c₀ (by omega),
    add_ok c₈ (mul_ok (lit_ok m g (show 2≤B by omega)) c₀ (by omega)) (by omega),
    add_ok c₈ (mul_ok (lit_ok m g (show 3≤B by omega)) c₀ (by omega)) (by omega),
    add_ok c₈ (mul_ok (lit_ok m g h₄) c₀ (by omega)) (by omega),
    mul_ok (lit_ok m g (by omega)) c₂ hq,lit_ok m g (by omega)⟩

theorem zone_ok (s m : Mem) (hk : k≤13) :
    Runs m (push (regs s L Q U a d p t w h) (span Q U)) B 5 (h+k*span Q U) (atZone k) := by
  let g := push (regs s L Q U a d p t w h) (span Q U)
  have hh := env.offset
  have := env.long.arithmetic
  have hk' := Nat.mul_le_mul_right (span Q U) hk
  have c₀ := slot_ok m 0 (s:=g) (x:=span Q U) rfl (show span Q U≤B by omega)
  have c₉ := slot_ok m 9 (s:=g) (x:=h) rfl (show h≤B by omega)
  exact add_ok c₉ (mul_ok (lit_ok m g (show k≤B by omega)) c₀ (by omega)) (by omega)

end KernelFit

end BSV2.Appendix.Product.Machine.Freq
