import BSV2.FlatBasic
import BSV2.LunaEdgesDirectoryLoop

/-! Simulate a loop using the actual cost of each visited body. -/
namespace BSV2.RAM.Flat
open Trace
open Directory.TraceParts

theorem loop_sim {B t P : ℕ} (f g : ℕ → Mem → Trace Mem)
    (hs : ∀ i v m, atBase t m = v →
      Good B (f i v).ticks (f i v).out (f i v) → Sim B t P m (f i v) (g i m))
    (l : ℕ) (hl : l ≤ P) {v m : Mem} (he : atBase t m = v)
    (hf : Good B (loop f v l).ticks (loop f v l).out (loop f v l)) :
    Sim B t P m (loop f v l) (loop g m l) := by
  induction l with
  | zero =>
    exact ⟨m,(good_pay m (Nat.zero_le P) 2).mono (by change 2≤2*3; omega),he,
      Keeps.refl _ _ _⟩
  | succ l ih =>
    change Good B _ _ ((loop f v l).bind fun a => (f l a).bind fun b => pay b 3 (l+1)) at hf
    have hp := left hf
    have hr := right hf
    have hb := left hr
    obtain ⟨w₁,hw₁,he₁,hk₁⟩ := ih (by omega) (hp.mono (by omega))
    obtain ⟨w₂,hw₂,he₂,hk₂⟩ := hs l _ _ he₁ hb
    refine ⟨w₂,?_,?_,hk₁.trans hk₂⟩
    · change Good P _ w₂ ((loop g m l).bind fun a =>
        (g l a).bind fun b => pay b 3 (l+1))
      apply Good.mono (hw₁.bind (hw₂.bind (good_pay w₂ (show l+1≤P by omega) 3)))
      change (loop f v l).ticks*3 + ((f l (loop f v l).out).ticks*3+3) ≤
        ((loop f v l).ticks + ((f l (loop f v l).out).ticks+3))*3
      omega
    · simpa only [loop,Trace.bind,Trace.pay] using he₂

end BSV2.RAM.Flat
