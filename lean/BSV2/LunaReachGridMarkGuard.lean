import BSV2.LunaReachGridMarks

/-! A failed guard leaves the bitmap unchanged and pays no marking cost. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc R : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}

theorem MarksSet.guard {P : X → Prop} [DecidablePred P]
    (test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Test Δ (fun y => P (f y)))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => S (f y))) :
    MarksSet Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then S y else ∅) := by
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
  rw [ite_eq_right no,union_empty]
  exact ⟨Commit.refl _ _ _ _,(H y).2⟩

end
end BSV2.RAM.GridRun.Job.WideJob

