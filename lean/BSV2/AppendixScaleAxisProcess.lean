import BSV2.AppendixScaleAxisStep

/-! Scanning all axes yields a source row and its complete coefficient. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B U l a d u h r q F G c g : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)}

namespace Setup
variable (env : Setup b B l U G F (total I) c h)
include env

theorem step_ok [Fact (1<b)] (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) (hs : State W C M J x m h i.val) :
    ∃ v, Cmd.Runs m (loopRegs s U G F r u q g a d h (Radix.code C x).val i.val)
        B (stepTime b U) v (step b l) ∧ Keeps h (room U) m v ∧
      State W C M J x v h (i.val+1) := by
  obtain ⟨v,hv,hk,hp⟩ := env.accumulate_ok s i x hi hs
  have hc := env.before
  have hiv := hi.transfer (fun j hj => hk _ (Or.inl (by omega)))
  have hidx := (hk h (Or.inl (by omega))).trans hs.index
  have hbase := (hk (h+1) (Or.inl (by omega))).trans hs.radix
  obtain ⟨w,hw,hwk,hs₁,hs₂⟩ := env.record_ok s i x hiv hidx hbase
  have hroom : room U=2+(U+constSize U) := by unfold room;omega
  refine ⟨w,(Cmd.seq_ok hv hw).mono (by unfold stepTime;omega),?_,⟨hs₁,hs₂,?_⟩⟩
  · rw [hroom]
    exact (hk.subset (by omega) (by omega)).trans (hwk.subset le_rfl (by omega))
  · exact hp.transfer hwk (Or.inr le_rfl)

theorem process_ok [Fact (1<b)] (s : Mem) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) :
    ∃ v, Cmd.Runs m (workRegs s U G F r u q g a d h (Radix.code C x).val)
        B (processTime b G U) v (process b l) ∧ Keeps h (room U) m v ∧
      v h=(Radix.code C (shifted M J x)).val ∧
      Vector v (h+2) (spread 1 (W.encode ((Mono.parallel (Mono.mask M J)).scale x))) := by
  let z := workRegs s U G F r u q g a d h (Radix.code C x).val
  let P := fun i v => Keeps h (room U) m v ∧ State W C M J x v h i
  obtain ⟨v,hv,hk,hs⟩ := env.initial s m W C M J x r u q g a d
  have hnext (i : ℕ) (hig : i<G) (v : Mem) (hv : P i v) :
      ∃ w, Cmd.Runs v (push z i) B (stepTime b U) w (step b l) ∧ P (i+1) w := by
    have hc := env.before
    have hiv := hi.transfer (fun j hj => hv.1 _ (Or.inl (by omega)))
    obtain ⟨w,hw,hwk,hws⟩ := env.step_ok s ⟨i,hig⟩ x hiv hv.2
    exact ⟨w,hw,hv.1.trans hwk,hws⟩
  have hG := slot_ok v 1 (s:=z) (x:=G) rfl env.arity
  obtain ⟨w,hw,hwk,hws⟩ := Cmd.repeat_const hG P ⟨hk,hs⟩ hnext
  refine ⟨w,(Cmd.seq_ok hv hw).mono (by unfold processTime;omega),hwk,?_,?_⟩
  · rw [hws.index,source_last]
  · simpa only [multiplier,prefix_all,Mono.parallel] using hws.packed

end Setup
end BSV2.Appendix.Product.Machine.Scale.Axis
