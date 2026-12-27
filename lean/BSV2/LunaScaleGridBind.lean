import BSV2.LunaScaleGridGuard
import BSV2.LunaReachGridMarkBind
import BSV2.LunaSectionGridPlateTransfer

/-! Read a generated scalar into a register during a grid update. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {dst loc R S a : X → ℕ} {B : ∀ y, Plate (u y)}
theorem Accrues.bind (gen : Generated Γ u a)
    (hl : Frozen Γ loc) (hd : ∀ y, dst y + extent (u y) ≤ loc y) (ha : Wide Γ a)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => a (f y)) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => B (f y))) :
    Accrues Γ u dst loc R B := by
  intro Y Δ f t A H
  refine (gen.scope t).bind (hl.scope t) (t.wide ha) ?_
  intro Z Θ g r G read
  have K := next (t.trans r) (fun y => (H (g y)).1.trans (.of_above (G y))) read
  have s := K (.refl _) (fun y => A (g y))
    (fun y => ⟨Commit.refl _ _ _ _,hold (H (g y)).2 (G y) (hd _)⟩)
  exact s.post fun y _ hw => ⟨(Commit.of_above (G y)).trans hw.1,hw.2⟩

theorem Accrues.cost (k c : ℕ) (h : Accrues Γ u dst loc R B)
    (he : ∀ y, R y+1 ≤ c*((S y+1)*limit (u y).val.n^k)) : Accrues Γ u dst loc S B :=
  fun _ _ _ t A H => (h t A H).cost (c:=c) (k:=k) (fun _ => he _)

end
end BSV2.RAM.GridRun.Job.WideJob
