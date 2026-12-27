import BSV2.AppendixProductExtensionCode

/-! The intermediate projection or lift always starts at h+2*U
or earlier. This leaves enough room for the doubled-size inverse call. -/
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

namespace Cell
variable [Fact (1<b)] [NeZero L] (env : Cell b L B l U a d p t h)
include env

theorem forward_ok (s : Mem) (ht : Tables m a d U P)
    (hx : Vector m p xs) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h false) B (extBase b U) v (extForward b l) ∧
      Keeps h (extSize U) m v ∧ Vector v (h+2*U) (extendMul L P U xs ys) := by
  let g := extRegs s L U a d p t h false
  obtain ⟨h₁,_,_,h₂,h₃,_⟩ := env.places
  have ha := env.inverse
  have hd := env.front
  obtain ⟨c₀,c₁,_,_,c₄,c₅,c₆,_,_,c₉⟩ := env.slots s m false
  obtain ⟨v,hv,hk,hxv⟩ := env.rank.single g env.first env.second h₂ hx hy
  have r₁ := Cmd.call_ok (.cons c₀ (.cons c₉ (.cons c₁ (.cons c₄ (.cons c₅ (.cons c₆ .nil)))))) hv
  obtain ⟨v₀,v₁,v₂,v₃,_,_,v₆,_,v₈,_⟩ := env.slots s v false
  have ht' := ht.transfer hk ha hd
  obtain ⟨w,hw,kw,hy'⟩ := descend_ok (h:=h+2*U) env.rank g
    (by omega) (by omega) le_rfl h₁ ht'.inverse ht'.front hxv
  have r₂ := Cmd.call_ok (.cons v₀ (.cons v₁ (.cons v₂ (.cons v₃ (.cons v₆ (.cons v₈ .nil)))))) hw
  have hb : 9*U^2≤extSize U := by unfold extSize;omega
  exact ⟨w,(Cmd.seq_ok r₁ r₂).mono (by unfold extBase;omega),
    (hk.subset le_rfl (Nat.add_le_add_left hb h)).trans (kw.subset (by omega) h₃),hy'⟩

theorem backward_ok (s : Mem) (ht : Tables m a d U P)
    (hx : Vector m p xs) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h true) B (extBase b U) v (extBackward b l) ∧
      Keeps h (extSize U) m v ∧ Vector v (h+2*U) (extendBack L P U xs ys) := by
  let g := extRegs s L U a d p t h true
  obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := env.places
  have hp := env.first
  obtain ⟨c₀,c₁,c₂,c₃,_,c₅,c₆,_,_,_⟩ := env.slots s m true
  obtain ⟨v,hv,hk,hxv⟩ := ascend_ok env.rank g env.inverse env.front env.second
    (by omega) ht.inverse ht.front hy
  have r₁ := Cmd.call_ok (.cons c₀ (.cons c₁ (.cons c₂ (.cons c₃ (.cons c₅ (.cons c₆ .nil)))))) hv
  obtain ⟨v₀,v₁,_,_,v₄,_,v₆,_,v₈,_⟩ := env.slots s v true
  obtain ⟨w,hw,kw,hy'⟩ := adjoint_ok (h:=h+2*U) env.fit g
    (by omega) (by omega) h₂ (hx.transfer hk (Or.inl hp)) hxv
  have r₂ := Cmd.call_ok (.cons v₀ (.cons v₁ (.cons v₄ (.cons v₆ (.cons v₈ .nil))))) hw
  exact ⟨w,(Cmd.seq_ok r₁ r₂).mono (by unfold extBase;omega),
    (hk.subset le_rfl (by omega)).trans (kw.subset (by omega) h₄),hy'⟩

theorem extension_ok (s : Mem) (rev : Bool) (ht : Tables m a d U P)
    (hx : Vector m p xs) (hy : Vector m t ys) :
    ∃ v, Cmd.Runs m (extRegs s L U a d p t h rev) B (extTime b U) v (extension b l) ∧
      Keeps h (extSize U) m v ∧ Vector v h (extensionResult P rev xs ys) := by
  let g := extRegs s L U a d p t h rev
  have hc : ∃ v, Cmd.Runs m g B (1+(1+extBase b U)) v
      (.branch (reg 7) (extBackward b l) (extForward b l)) ∧
      Keeps h (extSize U) m v ∧ Vector v (h+2*U) (extensionResult P rev xs ys) := by
    obtain ⟨_,_,_,_,_,_,_,h₇,_⟩ := env.slots s m rev
    cases rev
    · obtain ⟨v,hv,hk,hr⟩ := env.forward_ok s ht hx hy
      exact ⟨v,Cmd.no_ok h₇ _ hv,hk,hr⟩
    · obtain ⟨v,hv,hk,hr⟩ := env.backward_ok s ht hx hy
      exact ⟨v,Cmd.yes_ok h₇ one_ne_zero hv _,hk,hr⟩
  obtain ⟨v,hv,hk,hr⟩ := hc
  have h₀ := env.places.2.2.1
  obtain ⟨_,v₁,_,_,_,_,v₆,_,v₈,_⟩ := env.slots s v rev
  obtain ⟨w,hw,kw,hy'⟩ := copy_ok (h:=h) g env.fit.space
    (by omega) (by omega) (Or.inr (by omega)) hr
  have f := Cmd.call_ok (.cons v₁ (.cons v₈ (.cons v₆ .nil))) hw
  exact ⟨w,(Cmd.seq_ok hv f).mono (by unfold extTime;omega),
    hk.trans (kw.subset le_rfl (by unfold extSize;omega)),hy'⟩

end Cell

end BSV2.Appendix.Product.Machine
