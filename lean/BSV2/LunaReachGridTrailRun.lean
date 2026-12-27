import BSV2.LunaReachGridTrailScan

/-! Clear and populate the destination bitmap with the exact successor set. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {addr dst loc s : X → ℕ}
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
variable {U : ∀ y, Finset (AddressAt (u y))}
theorem Trail.run (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s) :
    Scaled Γ (fun i => limit (u i).val.n) (fun i => scanFee (u i) (s i) (U i) 0)
      (fun i w => MarkingSet (u i) (dst i) (loc i)
        (Row.advance (P i) (s i) (U i)) (Γ.mem i) w) := by
  have clear := clearFlags (u:=u) (loc:=loc) T.write (point_count (u:=u) T.live)
  have beginScan := Scaled.lift (fun i => limit (u i).val.n) clear
  refine (beginScan.mono (S:=fun i => scanFee (u i) (s i) (U i) 0)
    (fun _ => Nat.le_add_right ..)).chain (fun _ => Nat.pow_pos (by decide)) ?_
  intro Y Δ f t H
  have step := T.scope t (fun i => (H i).1)
  have work := (step.scan (N.scope t)).apply (A₀:=fun _ => ∅) (fun i => (H i).2)
  refine work.post fun i w hw => ?_
  have h := (H i).trans hw
  rw [empty_union,reached_eq] at h
  exact h


end
end BSV2.RAM.GridRun.Job.WideJob

