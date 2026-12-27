import BSV2.AppendixProductFrequencyKernel

/-! One execution produces the input-sized output. The weights and
both inputs may alias one another and are preserved in full. -/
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


theorem stage_short : stageSize Q U≤space Q U := by
  rw [space_eq]
  unfold stageSize
  omega

theorem fits (hl : Fit b L B l (2*span (2*Q) U)) (ha : a+U≤h) (hd : d+U≤h)
    (hp : p+Q*U≤h) (ht : t+Q*U≤h) (hw : w+2*(2*Q)*U≤h) (hh : h+space Q U≤B) :
    KernelFit b L B l Q U a d p t w h := by
  have hn := hl.order
  rw [double_span] at hn
  have hf := hl.shrink (u:=2*span Q U) (by omega) (by rw [double_span];omega)
  exact ⟨⟨hf,ha,hd,hp,ht,(Nat.add_le_add_left stage_short h).trans hh⟩,hl,hw,hh⟩

namespace KernelFit
variable [Fact (1<b)] [NeZero L] (env : KernelFit b L B l Q U a d p t w h)
include env

theorem run (s : Mem) (ht : Tables m a d U P)
    (hx : Sheet m p A) (hy : Sheet m t D₁) (hw : Sheet m w Y₁) :
    ∃ v, Cmd.Runs m (regs s L Q U a d p t w h) B (ticks b Q U) v
        (kernel b l) ∧ Keeps h (space Q U) m v ∧
      Sheet v h (result P A D₁ Y₁) := by
  let g := push (regs s L Q U a d p t w h) (span Q U)
  have hw' := env.weight
  have hh := env.offset
  have ht' := env.second
  have he := span_eq (Q:=Q) (U:=U)
  have c := env.activation s m
  have h₉ := slot_ok m 9 (s:=g) (x:=h) rfl (show h≤B by omega)
  obtain ⟨v,hv,hkv,hxv⟩ := env.toBlocks.forward g ht hx hy
  have r₁ := Cmd.call_ok (.cons (c.c₁) (.cons (c.c₂) (.cons (c.c₃) (.cons (c.c₄) (
    .cons (c.c₅) (.cons (c.c₆) (.cons (c.c₇) (.cons (h₉) .nil)))))))) hv
  have d' := env.activation s v
  have h₄ := env.zone_ok s v (show 4≤13 by decide)
  have h₅ := env.zone_ok s v (show 5≤13 by decide)
  obtain ⟨z,hz,hkz,hxz⟩ := env.upper.reverse g (by omega)
    (ht.transfer hkv env.inverse env.front) hxv (hw.transfer hkv (Or.inl hw'))
  have r₂ := Cmd.call_ok (.cons (d'.c₁) (.cons (d'.twice) (.cons (d'.c₃) (.cons (d'.c₄) (
    .cons (d'.c₅) (.cons (h₄) (.cons (d'.c₈) (.cons (h₅) .nil)))))))) hz
  have hh' : h+5*span Q U+4*span (2*Q) U=h+13*span Q U := by rw [double_span];omega
  rw [hh'] at hxz
  have u := env.activation s z
  have h₁₃ := env.zone_ok s z (show 13≤13 by decide)
  have h₉' := slot_ok z 9 (s:=g) (x:=h) rfl (show h≤B by omega)
  have hq := mul_ok u.c₂ u.c₃ (show Q*U≤B by omega)
  have hxr : Sheet z (h+13*span Q U) (result P A D₁ Y₁) := hxz.crop
  obtain ⟨y,ry,ky,hy'⟩ := copy_ok (h:=h) g env.fit.space
    (by omega) (by omega) (Or.inr (by omega)) hxr.flatten
  have r₃ := Cmd.call_ok (.cons hq (.cons h₁₃ (.cons h₉' .nil))) ry
  have hr := Cmd.save_ok (env.base s m) (Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃))
  refine ⟨y,hr.mono (by unfold ticks;omega),?_,Sheet.unflatten hy'⟩
  refine (hkv.subset le_rfl (Nat.add_le_add_left stage_short h)).trans
    ((hkz.subset (by omega) (by unfold space;omega)).trans (ky.subset le_rfl ?_))
  rw [space_eq]
  omega

end KernelFit

end BSV2.Appendix.Product.Machine.Freq
