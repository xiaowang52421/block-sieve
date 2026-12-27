import BSV2.LunaSelectGridRound
import BSV2.LunaSectionGridSelectOutliers

/-! Test both signed score tails at a numeric address of the visible grid. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {q : X → Request} {s : X → ℕ}
  {R : ∀ y, Fin (points (u y))}

theorem outliers_detect (link : Link (wideEnv p d b) Ξ u)
    (clock : Calc Ξ (fun y => (q y).ref)) (before : ∀ y, (q y).ref < clockAt (u y))
    (bound : Calc Ξ s) (c : Calc Ξ (fun y => (R y).val)) :
    Detect Ξ (fun y => access (u y) (R y) ∈ outliers (u y) (q y) (s y)) := by
  have paired := ((engine p d b).visible.scope link).pairing clock before
  have wide : Wide (wideEnv p d b).toFrame (fun z => points z) :=
    ((Bound.identity (wideEnv p d b).toFrame.words).raised b.C).mono (fun z => z.val.size.extent)
  have label := ((engine p d b).atlas.scope link).pointDecode R c (link.wide wide)
  have m0 : Marks Ξ (fun y => axes (u y))
      (fun y => axisValue (scores (u y) {(q y) with neg:=false}) (access (u y) (R y))) :=
    paired.marks label (neg:=fun _ => false) (.const 0)
  have m1 : Marks Ξ (fun y => axes (u y))
      (fun y => axisValue (scores (u y) {(q y) with neg:=true}) (access (u y) (R y))) :=
    paired.marks label (neg:=fun _ => true) (.const 1)
  have pos : Detect Ξ (fun y => access (u y) (R y) ∈
      SparseCount.above (scores (u y) {(q y) with neg:=false}) univ (s y)) := by
    apply (m0.full bound).congr
    intro y
    simp only [SparseCount.above,mem_filter,mem_univ,true_and,SparseCount.total_score]
  have neg : Detect Ξ (fun y => access (u y) (R y) ∈
      SparseCount.above (scores (u y) {(q y) with neg:=true}) univ (s y)) := by
    apply (m1.full bound).congr
    intro y
    simp only [SparseCount.above,mem_filter,mem_univ,true_and,SparseCount.total_score]
  apply ((pos.neg).and neg.neg).neg.congr
  intro y
  simp only [outliers,mem_union]
  tauto

end
end BSV2.RAM.GridRun.Job.WideJob
