import BSV2.RAMWorkFill
import BSV2.RecoverVector

/-! Conversion from a zero-based machine loop to the one-based
small column expected by the final output pass. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

theorem Work.collect {n : X → ℕ} {b : ℕ} {F : X → ℕ → ZMod b}
    (ha : Frozen Γ a) (hn : Quick Γ (fun x => (n x).sqrt))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (n (f y)).sqrt⦄, Frozen Δ (fun y => (i y).val) →
      (∀ y, Keeps (a (f y)+1) (i y).val (Γ.mem (f y)) (Δ.mem y)) →
      Quick Δ (fun y => (F (f y) ((i y).val+1)).val)) :
    Work Γ (fun x => (n x).sqrt) (fun x w =>
      Keeps (a x+1) (n x).sqrt (Γ.mem x) w ∧ Prefix.Input w (n x) (a x) (F x)) := by
  refine (Work.array (F:=fun x i => (F x (i+1)).val) (ha.add (.const 1)) hn ?_).post ?_
  · intro Y Δ f p i hi hi' G
    exact h p (i:=fun y => ⟨i y,hi' y⟩) hi G
  intro x w hw
  refine ⟨hw.1,fun i hi => ?_⟩
  have H := mem_initial.mp hi
  have z := hw.2 (i-1) (by omega)
  simpa only [show a x+1+(i-1)=a x+i by omega, show i-1+1=i by omega] using z

end BSV2.RAM
