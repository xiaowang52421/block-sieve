import BSV2.LunaSelectGridWeightBound
import BSV2.RAMWorkBranch

/-! Store the candidate count and pass the live register to the scan. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {loc s R : X → ℕ} {P : X → Mem → Prop}

theorem use_count (k : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Frozen Γ loc) (hs : Frozen Γ s) (bs : ∀ y, s y ≤ H (u y).val.n)
    (hw : Wide Γ (fun y => moveCount (u y) (s y)))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      Frozen Δ (fun y => s (f y)) →
      Frozen Δ (fun y => moveCount (u (f y)) (s (f y))) →
      Work Δ (fun y => R (f y)) (fun y => P (f y))) :
    Work Γ (fun y => (u y).val.cold k + R y) P := by
  obtain ⟨m,q⟩ := compile_count t ha.num hs bs hw
  have q' : Work Γ (fun y => (u y).val.cold k) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = moveCount (u y) (s y)) :=
    charge_setup (f:=fun y => (u y).val) k m q
      (fun y => (Nat.le_mul_of_pos_left _ (positive (u y))).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  refine q'.seq (S:=R) ?_
  intro Y Δ f v H
  have cc : Quick Δ (fun y => moveCount (u (f y)) (s (f y))) :=
    ((ha.scope v).num).read (fun y => (H y).2) (v.wide hw)
  refine Work.bind cc ?_
  intro Z Θ g w cm
  exact next (v.trans w.live) (fun z => by rw [w.memory z]; exact (H (g z)).1)
    (hs.scope (v.trans w.live)) cm

end
end BSV2.RAM.GridRun.Job.WideJob
