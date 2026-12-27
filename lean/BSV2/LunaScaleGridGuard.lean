import BSV2.LunaScaleGridLoop
import BSV2.RAMScaledBranch

/-! Charge for each test and update only the selected visits. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {dst loc R : X → ℕ} {B : ∀ y, Plate (u y)}
theorem Accrues.guard {P : X → Prop} [DecidablePred P]
    (test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Test Δ (fun y => P (f y)))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => B (f y))) :
    Accrues Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then B y else 0) := by
  intro Y Δ f t A H
  have g := test t (fun y => (H y).1)
  refine Scaled.guard g ?_ ?_
  · let p := (Δ.restrict (Subtype.val (p:=fun y => P (f y)))).live
    have K := next (t.trans p) (fun y => (H y.val).1) (fun y => y.property)
    have r := K (.refl _) (fun y => A y.val)
      (fun y => ⟨Commit.refl _ _ _ _,(H y.val).2⟩)
    refine (r.mono ?_).post ?_
    · intro y
      dsimp only [Function.comp_apply,id_eq]
      rw [ite_eq_left y.property]
    intro y w h
    dsimp only
    rw [ite_eq_left y.property]
    exact h
  intro y no
  dsimp only
  rw [ite_eq_right no,add_zero]
  exact ⟨Commit.refl _ _ _ _,(H y).2⟩

end
end BSV2.RAM.GridRun.Job.WideJob
