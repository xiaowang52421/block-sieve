import BSV2.AppendixProductLevelCalls

/-! Both directions in the same address convention. The output
overwrites the canonical area only after the final sheet is complete. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}
variable {ξ : ZMod b} {Z : Grid (V b L)}

namespace Task
variable (env : Task b L B q u n c l w k a h)
include env

theorem retreat_ok [NeZero b] (s : Mem) (ξ : ZMod b) (hx : Stored m a (q*n) (2*c) X) :
    ∃ v z, Cmd.Runs m (taskRegs s L q u n c l w k a h ξ.val) B (retreatTime b q u n c k)
        z (retreat b) ∧
      Keeps h ((k+1)*(q*n*c)) m v ∧ Keeps a (q*(2*u)) v z ∧
      Stored z a q (2*u) (up w n c l k (fun _ => ξ) X) := by
  let g := taskRegs s L q u n c l w k a h ξ.val
  have ha := env.args s ((ZMod.val_lt ξ).le.trans env.layers.space.base)
  have h₀ := env.layers.head_bound
  have h₁ := env.child
  have h₄ := env.layers.bound.2.2.2.2.2
  obtain ⟨v,hv,hkv,hxv⟩ := env.layers.fold_ok g hx (by omega) (Or.inl h₁)
  obtain ⟨z,hz,hkz,hxz⟩ := env.layers.fft_ok g hxv
  obtain ⟨v',hv',hkv',hxv'⟩ := env.sealing.seal_ok g ξ hxz
  have r₁ := Cmd.call_ok (ha.foldArgs m) hv
  have r₂ := Cmd.call_ok (ha.fftArgs v) hz
  have r₃ := Cmd.call_ok (ha.sealArgs z h₄ env.order) hv'
  have he := Nat.le_mul_of_pos_left (q*n*c) (Nat.succ_pos k)
  exact ⟨z,v',(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono
    (le_of_eq (by unfold retreatTime;ring)),
    (hkv.subset le_rfl (Nat.add_le_add_left he h)).trans hkz,hkv',hxv'⟩

theorem merge_ok [NeZero b] [Nontrivial (V b L)] (s : Mem) (ξ : ZMod b)
    (hz : ξ*(l : ZMod b)=1) (hl : Level l u n c w k)
    (X Y : Grid (V b L))
    (hx : Stored m a (q*n) (2*c) (convolve c (down u w n c l k X) (down u w n c l k Y))) :
    ∃ v z, Cmd.Runs m (taskRegs s L q u n c l w k a h (ξ^k).val) B
        (retreatTime b q u n c k) z (retreat b) ∧
      Keeps h ((k+1)*(q*n*c)) m v ∧ Keeps a (q*(2*u)) v z ∧
      Stored z a q (2*u) (convolve u X Y) := by
  have he : (fun _ : Fin L => ξ)*(l : V b L)=1 := by
    funext i
    simp only [Pi.mul_apply,Pi.natCast_apply,Pi.one_apply,hz]
  have hp : (fun _ : Fin L => ξ^k) = (fun _ : Fin L => ξ)^k := by
    funext i
    rw [Pi.pow_apply]
  obtain ⟨v,z,hr,hv,hk,hy⟩ := env.retreat_ok s (ξ^k) hx
  rw [hp] at hy
  refine ⟨v,z,hr,hv,hk,fun i hi j hj => ?_⟩
  have ht := level_merge hl (fun _ : Fin L => ξ) he X Y i ⟨j,hj⟩
  rw [← show _ = convolve u X Y i j from ht]
  exact hy i hi j hj

theorem advance_le :
    advanceTime b q n c k ≤ 61+(q*n*c)*(k+1)*(passCost b+80) := by
  have h := env.layers.time_le
  unfold advanceTime
  nlinarith only [h,Nat.zero_le (q*n*c*k),Nat.zero_le (q*n*c*passCost b)]

theorem retreat_le :
    retreatTime b q u n c k ≤ 69+(q*n*c*(k+1)+q*u)*(passCost b+53) := by
  have h := env.layers.time_le
  unfold retreatTime
  unfold passCost at *
  nlinarith only [h,Nat.zero_le (q*n*c),Nat.zero_le (q*n*c*mixCost b),Nat.zero_le (q*u)]

end Task

end BSV2.Appendix.Product.Machine
