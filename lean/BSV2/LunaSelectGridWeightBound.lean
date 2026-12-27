import BSV2.LunaSelectGridWeight

/-! The generated scale weight is bounded by the number of axes. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {l s : X → ℕ}

theorem scaleWeight_grid_le (m l β i : ℕ) : scaleWeight m l β i ≤ m := by
  unfold scaleWeight
  split
  · exact ((SparseCount.mem_validScales.mp ‹_›).2).trans (Nat.div_le_self ..)
  · exact Nat.zero_le _

theorem scaleWeight_bound (z : WideJob p d b) (β i : ℕ) :
    scaleWeight (axes z) (ell z.val.n) β i ≤ 2*H z.val.n :=
  (scaleWeight_grid_le ..).trans (axes_le z)

theorem scaleWeight_wide (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Wide Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)) := by
  have h : Wide Γ (fun y => H (u y).val.n) :=
    (Bound.identity Γ.words).mono fun y =>
      ((limit_height _).trans (u y).val.size.room).trans_eq (t.size y).symm
  exact ((Bound.const 2).mul h).mono fun y => scaleWeight_bound (u y) _ _

end
end BSV2.RAM.GridRun.Job.WideJob
