import BSV2.AppendixProductFrequencyForward

/-! Lift the doubled rows, apply the transposed base multiplication
and remove the Kronecker gaps. -/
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


theorem reverse (s : Mem) (hw : t+2*Q*U≤h) (ht : Tables m a d U P)
    (hx : Sheet m p A) (hy : Sheet m t T) :
    ∃ v, Cmd.Runs m (stageRegs s L Q U a d p t h) B (stageTime b Q U) v
        (reverseCode b l) ∧ Keeps h (stageSize Q U) m v ∧
      Sheet v (h+4*span Q U) (pull P A T) := by
  let g := slots s L Q U a d p t h
  obtain ⟨h₁,_,h₃,h₄⟩ := env.ranges
  have ha := env.inverse
  have hd := env.front
  obtain ⟨v,hv,hkv,hxv⟩ := env.enter s hx
  have c := env.active s v
  have eg : RowsFit b L B l (2*Q) U a d t (h+span Q U) :=
    ⟨env.rank,by omega,by omega,by omega,by omega⟩
  obtain ⟨w,rw',hkw,hyw⟩ := eg.lift_ok g (ht.transfer hkv ha hd) (hy.transfer hkv (Or.inl hw))
  have r₂ := Cmd.call_ok (.cons c.c₁ (.cons c.twice (.cons c.c₃ (.cons c.c₄ (
    .cons c.c₅ (.cons c.c₇ (.cons c.z₁ .nil))))))) rw'
  have f := env.active s w
  obtain ⟨z,hz,hkz,hxz⟩ := adjoint_ok env.fit g (by omega) (by omega) h₄
    (hxv.transfer hkw (Or.inl le_rfl)) (Sheet.lifted hyw)
  have r₃ := Cmd.call_ok (.cons f.c₁ (.cons f.c₀ (.cons f.c₈ (.cons f.z₁ (
    .cons f.z₃ .nil))))) hz
  have eq₀ : 2*U*Q=span Q U := rfl
  have eq₁ := span_eq (Q:=Q) (U:=U)
  have j := env.active s z
  obtain ⟨u,hu,hku,hyu⟩ := extract_ok (h:=h+4*span Q U) g env.fit.space env.pos.2.1
    env.pos.1 (by omega) (by omega) hxz
  have r₄ := Cmd.call_ok (.cons j.c₁ (.cons j.c₂ (.cons j.c₃ (.cons j.z₃ (
    .cons j.z₄ .nil))))) hu
  have run := Cmd.save_ok (env.span_ok s m)
    (Cmd.seq_ok hv (Cmd.seq_ok r₂ (Cmd.seq_ok r₃ r₄)))
  refine ⟨u,run.mono (by unfold stageTime;omega),?_,hyu⟩
  unfold stageSize
  rw [grid_eq] at hkw
  rw [adjointSize,mul_pow 2 (span Q U)] at hkz
  exact (hkv.subset le_rfl (by omega)).trans ((hkw.subset (by omega) (by omega)).trans
    ((hkz.subset (by omega) (by omega)).trans (hku.subset (by omega) (by omega))))

end Blocks

end BSV2.Appendix.Product.Machine.Freq
