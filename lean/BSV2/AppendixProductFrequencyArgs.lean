import BSV2.AppendixProductFrequencyPlan

/-! All addresses and loop limits in the common activation frame. -/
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


def slots (s : Mem) (L Q U a d p t h : ℕ) :=
  push (stageRegs s L Q U a d p t h) (span Q U)
structure Ports (m g : Mem) (B L Q U a d p t h : ℕ) : Prop where
  c₀ : Runs m g B 1 (span Q U) (reg 0)
  c₁ : Runs m g B 1 L (reg 1)
  c₂ : Runs m g B 1 Q (reg 2)
  c₃ : Runs m g B 1 U (reg 3)
  c₄ : Runs m g B 1 a (reg 4)
  c₅ : Runs m g B 1 d (reg 5)
  c₆ : Runs m g B 1 p (reg 6)
  c₇ : Runs m g B 1 t (reg 7)
  c₈ : Runs m g B 1 h (reg 8)
  z₁ : Runs m g B 3 (h+span Q U) zoneOne
  z₂ : Runs m g B 5 (h+2*span Q U) (zone 2)
  z₃ : Runs m g B 5 (h+3*span Q U) (zone 3)
  z₄ : Runs m g B 5 (h+4*span Q U) (zone 4)
  twice : Runs m g B 3 (2*Q) twoRows
  one : Runs m g B 1 1 (lit 1)

namespace Blocks
variable (env : Blocks b L B l Q U a d p t h)
include env

theorem variable_bounds : 2*Q≤B ∧ 2*U≤B ∧ 4≤B := by
  have h := env.short.arithmetic
  have hq := Nat.le_mul_of_pos_right Q env.pos.2.1
  have hu := Nat.le_mul_of_pos_left U env.pos.1
  rw [span_eq] at h
  omega

theorem span_ok (s m : Mem) :
    Runs m (stageRegs s L Q U a d p t h) B 5 (span Q U) spanE := by
  let g := stageRegs s L Q U a d p t h
  obtain ⟨hq,hu,h₄⟩ := env.variable_bounds
  have hh := env.ranges.1
  have c₁ := slot_ok m 1 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=U) rfl (show U≤B by omega)
  exact mul_ok (mul_ok (lit_ok m g (show 2≤B by omega)) c₂ hu)
    c₁ (show span Q U≤B by omega)

variable [NeZero b]

theorem active (s m : Mem) :
    Ports m (slots s L Q U a d p t h) B L Q U a d p t h := by
  let g := slots s L Q U a d p t h
  obtain ⟨hq,hu,h₄⟩ := env.variable_bounds
  have hh := env.ranges.1
  have ha := env.inverse
  have hd := env.front
  have hp := env.first
  have ht := env.second
  have c₀ := slot_ok m 0 (s:=g) (x:=span Q U) rfl (show span Q U≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=Q) rfl (show Q≤B by omega)
  have c₈ := slot_ok m 8 (s:=g) (x:=h) rfl (show h≤B by omega)
  exact ⟨c₀,slot_ok m 1 rfl env.fit.space.lanes,c₂,slot_ok m 3 (x:=U) rfl (by omega),
    slot_ok m 4 (x:=a) rfl (by omega),slot_ok m 5 (x:=d) rfl (by omega),
    slot_ok m 6 (x:=p) rfl (by omega),slot_ok m 7 (x:=t) rfl (by omega),c₈,
    add_ok c₈ c₀ (by omega),
    add_ok c₈ (mul_ok (lit_ok m g (show 2≤B by omega)) c₀ (by omega)) (by omega),
    add_ok c₈ (mul_ok (lit_ok m g (show 3≤B by omega)) c₀ (by omega)) (by omega),
    add_ok c₈ (mul_ok (lit_ok m g h₄) c₀ (by omega)) (by omega),
    mul_ok (lit_ok m g (by omega)) c₂ hq,lit_ok m g (by omega)⟩

theorem enter (s : Mem) (hx : Sheet m p A) :
    ∃ v, Cmd.Runs m (slots s L Q U a d p t h) B (10+insertTime Q U) v firstCall ∧
      Keeps h (span Q U) m v ∧ Vector v h (deposit Kronecker.flat A) := by
  have hh := env.ranges.1
  let g := slots s L Q U a d p t h
  have c := env.active s m
  obtain ⟨v,hv,hk,hy⟩ := insert_ok g env.fit.space env.pos.2.1 env.pos.1 env.first
    (show h+span Q U≤B by omega) hx
  exact ⟨v,Cmd.call_ok (.cons c.c₁ (.cons c.c₂ (.cons c.c₃ (.cons c.c₆ (.cons c.c₈ .nil)))))
    hv,hk,hy⟩

end Blocks

end BSV2.Appendix.Product.Machine.Freq
