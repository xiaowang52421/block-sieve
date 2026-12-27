import BSV2.LunaSectionTransitionWalk
import BSV2.LunaSectionSteps

/-! A cycle visits the two actual program pieces for every clock tick. -/
namespace BSV2.Appendix.Gen.Emit.Frozen
variable {X : Type} {Γ : Frame X} {i : X → ℕ}

theorem sectionHalf (hi : Frozen Γ i) : Frozen Γ (fun x => i x/2) :=
  fun _ _ _ t => (hi t).quot (.const 2) (fun _ => by decide)

end BSV2.Appendix.Gen.Emit.Frozen

namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem sectionIndex_half_lt (z : WideJob p d b) {i : ℕ}
    (hi : i < (sectionProgram z).length) : i/2 < clockAt z := by
  rw [sectionProgram_length] at hi
  omega

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {rev : Bool} {j R : X → ℕ} {I : ∀ x, ℕ → Buffers (u x)}

theorem Transition.cycle (t : Live (frame p d b) Γ (fun x => (u x).val))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < (sectionProgram (u (f y))).length) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y)) (fun y => I (f y) (i y+1)) (fun y => R (f y))) :
    Transition Γ u rev j (fun x => I x 0) (fun x => I x (2*clockAt (u x)))
      (fun x => 2*clockAt (u x)*(R x+1)) := by
  have ha : Frozen Γ (fun x => 2*clockAt (u x)) :=
    (Frozen.const 2).mul (clock_frozen.scope t)
  have hw := Transition.walk (u:=u) (rev:=rev) (j:=j) (I:=I) (U:=fun x _ => R x) ha
    (by
      intro Y Δ f v i hi hil
      apply h v hi
      intro y
      rw [sectionProgram_length]
      exact hil y)
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using hw

theorem Transition.cycleDown (t : Live (frame p d b) Γ (fun x => (u x).val))
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < (sectionProgram (u (f y))).length) →
      Transition Δ (fun y => u (f y)) rev (fun y => j (f y))
        (fun y => I (f y) (i y+1)) (fun y => I (f y) (i y)) (fun y => R (f y))) :
    Transition Γ u rev j (fun x => I x (2*clockAt (u x))) (fun x => I x 0)
      (fun x => 2*clockAt (u x)*(R x+1)) := by
  have ha : Frozen Γ (fun x => 2*clockAt (u x)) :=
    (Frozen.const 2).mul (clock_frozen.scope t)
  have hw := Transition.walkDown (u:=u) (rev:=rev) (j:=j) (I:=I) (U:=fun x _ => R x) ha
    (by
      intro Y Δ f v i hi hil
      apply h v hi
      intro y
      rw [sectionProgram_length]
      exact hil y)
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using hw

end
end BSV2.RAM.Main.Job.WideJob
