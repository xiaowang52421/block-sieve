import BSV2.AppendixProductFrequencyArgs

/-! Two padded operands, one base-ring product, then row reductions. -/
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

namespace Blocks
variable [Fact (1<b)] [NeZero L] (env : Blocks b L B l Q U a d p t h)
include env


theorem forward (s : Mem) (ht : Tables m a d U P)
    (hx : Sheet m p A) (hy : Sheet m t D₁) :
    ∃ v, Cmd.Runs m (stageRegs s L Q U a d p t h) B (stageTime b Q U) v
        (forwardCode b l) ∧ Keeps h (stageSize Q U) m v ∧
      Sheet v (h+4*span Q U) (contract P A D₁) := by
  let g := slots s L Q U a d p t h
  obtain ⟨h₁,h₂,h₃,_⟩ := env.ranges
  have ha := env.inverse
  have hd := env.front
  have ht' := env.second
  obtain ⟨v,hv,hkv,hxv⟩ := env.enter s hx
  have c := env.active s v
  obtain ⟨w,hw,hkw,hyw⟩ := insert_ok (h:=h+span Q U) g env.fit.space env.pos.2.1 env.pos.1
    (by omega) (show h+span Q U+span Q U≤B by omega) (hy.transfer hkv (Or.inl ht'))
  have r₂ := Cmd.call_ok (.cons c.c₁ (.cons c.c₂ (.cons c.c₃ (.cons c.c₇ (
    .cons c.z₁ .nil))))) hw
  have d' := env.active s w
  obtain ⟨z,hz,hkz,hxz⟩ := env.short.single g (by omega) (by omega) h₂
    (hxv.transfer hkw (Or.inl le_rfl)) hyw
  have r₃ := Cmd.call_ok (.cons (d'.c₁) (.cons (d'.one) (.cons (d'.c₀) (.cons (d'.c₈) (
    .cons (d'.z₁) (.cons (d'.z₂) .nil)))))) hz
  have ht'' := ((ht.transfer hkv ha hd).transfer hkw (by omega) (by omega)).transfer hkz
    (by omega) (by omega)
  have eq₁ : 2*Q*U=span Q U := by unfold span;ring
  have eq₂ : 2*Q*(2*U)=2*span Q U := by unfold span;ring
  have eg : RowsFit b L B l (2*Q) U a d (h+2*span Q U) (h+4*span Q U) :=
    ⟨env.rank,by omega,by omega,by omega,h₃⟩
  have f := env.active s z
  have hxz' : Vector z (h+2*span Q U) (Kronecker.packed A D₁) := hxz
  obtain ⟨u,hu,hku,hyu⟩ := eg.reduce_ok g (by omega) ht'' (Sheet.product hxz')
  have r₄ := Cmd.call_ok (.cons f.c₁ (.cons f.twice (.cons f.c₃ (.cons f.c₄ (
    .cons f.c₅ (.cons f.z₂ (.cons f.z₄ .nil))))))) hu
  have run := Cmd.save_ok (env.span_ok s m)
    (Cmd.seq_ok hv (Cmd.seq_ok r₂ (Cmd.seq_ok r₃ r₄)))
  refine ⟨u,run.mono (by unfold stageTime;omega),?_,hyu⟩
  unfold stageSize
  change Keeps (h+span Q U) (span Q U) v w at hkw
  rw [grid_eq] at hku
  exact (hkv.subset le_rfl (by omega)).trans ((hkw.subset (by omega) (by omega)).trans
    ((hkz.subset (by omega) (by omega)).trans (hku.subset (by omega) (by omega))))

end Blocks

end BSV2.Appendix.Product.Machine.Freq
