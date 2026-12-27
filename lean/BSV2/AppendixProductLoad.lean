import BSV2.AppendixProductCore

/-! Staging arbitrary source arrays. The two inputs may coincide,
and either can occupy the output region: both are copied before the
first destructive update to the product. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

structure Sources (B Q U h a d : ℕ) : Prop where
  first : a+Q*U≤B
  second : d+Q*U≤B
  copyLeft : Apart a (Q*U) (left h Q U) (Q*U)
  keepRight : Apart d (Q*U) (left h Q U) (Q*U)
  copyRight : Apart d (Q*U) (right h Q U) (Q*U)

theorem Sources.before (ha : a+Q*U≤h) (hd : d+Q*U≤h) (hh : h≤B) :
    Sources B Q U h a d :=
  ⟨ha.trans hh,hd.trans hh,Or.inl (ha.trans (Nat.le_add_right ..)),
    Or.inl (hd.trans (Nat.le_add_right ..)),Or.inl (hd.trans (Nat.le_add_right ..))⟩

def regs (s : Mem) (L Q U a d h : ℕ) := frame s [L,Q,U,a,d,h]
def loadInputs := Cmd.seq
  (.call [reg 4,reg 1,reg 2,reg 11] blit) (.call [reg 5,reg 1,reg 2,reg 12] blit)
def volumeE := op .mul (reg 1) (op .mul (reg 2) (reg 2))
def areaE (j : ℕ) := op .add (reg 5) (op .mul (lit j) volumeE)
def arguments := [reg 0,reg 1,reg 2,reg 5,areaE 2,areaE 4,areaE 6,bitsE (reg 2)]
def product (ξ : ZMod b) (l : ℕ) := Cmd.call arguments (.seq loadInputs (core ξ l))
def startTime (U : ℕ) := 53+8*bits U
def loadTime (Q U : ℕ) := 30+46*(Q*U)
def time (b l Q U : ℕ) := startTime U+loadTime Q U+coreTime b l Q U

namespace Arena
variable [NeZero b] (env : Arena b L B Q U l h)
include env

theorem arguments_ok (s m : Mem) (a d : ℕ) :
    Args m (regs s L Q U a d h) B (startTime U)
      [L,Q,U,h,left h Q U,right h Q U,temp h Q U,bits U] arguments := by
  let g := regs s L Q U a d h
  have h₁ := env.peak
  have h₂ := env.arithmetic
  have h₃ := Nat.le_mul_of_pos_left (U^2) env.rows
  have h₄ := env.capacity env.start
  unfold storage volume at h₁
  have hL := slot_ok m 0 (s:=g) (x:=L) rfl env.space.lanes
  have hQ := slot_ok m 1 (s:=g) (x:=Q) rfl h₄.1
  have hU := slot_ok m 2 (s:=g) (x:=U) rfl h₄.2.1
  have hh := slot_ok m 5 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hs : Runs m g B 5 (volume Q U) volumeE := by
    rw [volume,sq]
    rw [sq] at h₁ h₃
    exact mul_ok hQ (mul_ok hU hU (by omega)) (by omega)
  have hv (j : ℕ) (hj : j≤6) : Runs m g B 9 (area h Q U j) (areaE j) := by
    have hj' := Nat.mul_le_mul_right (volume Q U) hj
    have hk := env.peak
    unfold storage at hk
    exact add_ok hh (mul_ok (lit_ok m g (show j≤B by omega)) hs (by omega)) (by omega)
  have he := bitsE_ok hU env.order (by omega)
  rw [show startTime U=2+(2+(2+(2+(10+(10+(10+((1+13+8*bits U)+1+0))))))) by
    unfold startTime;omega]
  exact .cons hL (.cons hQ (.cons hU (.cons hh (.cons (hv 2 (by decide))
    (.cons (hv 4 (by decide)) (.cons (hv 6 (by decide)) (.cons he .nil)))))))

end Arena

end BSV2.Appendix.Product.Machine
