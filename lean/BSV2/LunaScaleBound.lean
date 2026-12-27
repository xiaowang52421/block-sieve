import BSV2.LunaScaleRootWork

/-! Bound every scale weight by the number of axes, for subsequent reads. -/
namespace BSV2.RAM.Gen

theorem scaleWeight_le (m l β i : ℕ) : scaleWeight m l β i ≤ m := by
  classical
  unfold scaleWeight
  split
  · exact ((SparseCount.mem_validScales.mp ‹_›).2).trans (Nat.div_le_self ..)
  · exact Nat.zero_le _

end BSV2.RAM.Gen

namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {l s : X → ℕ}

theorem scaleWeight_bound (z : WideJob p d b) (β i : ℕ) :
    scaleWeight (axes z) (ell z.val.n) β i ≤ 2*H z.val.n :=
  (scaleWeight_le ..).trans (axes_le z)

theorem scaleWeight_wide (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Wide Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)) := by
  have h : Wide Γ (fun y => H (u y).val.n) :=
    (Bound.identity Γ.words).mono fun y =>
      (((u y).val.height_bound).trans (Nat.le_add_right ..)).trans_eq (t.size y).symm
  exact ((Bound.const 2).mul h).mono fun y => scaleWeight_bound (u y) _ _

end
end BSV2.RAM.Main.Job.WideJob
