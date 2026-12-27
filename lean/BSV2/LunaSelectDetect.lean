import BSV2.LunaSelectOutliers
import BSV2.RAMSheetBill

/-! Test the two complete score tails at an arbitrary indexed site. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]
variable {Ξ : Scope X} {u : X → WideJob p d b} {q : X → Request} {s : X → ℕ}
  {R : ∀ y, Fin (u y).val.P.N}

theorem outliers_detect (link : Link (wideEnv p d b) Ξ u)
    (clock : Calc Ξ (fun y => (q y).ref)) (before : ∀ y, (q y).ref < clockAt (u y))
    (bound : Calc Ξ s) (c : Calc Ξ (fun y => (R y).val)) :
    Detect Ξ (fun y => access (u y) (R y) ∈ outliers (u y) (q y) (s y)) := by
  have paired := ((engine p d b).visible.scope link).pairing clock before
  have label := (engine p d b).label link R c
  have m0 : Marks Ξ (fun y => axes (u y))
      (fun y => SparseCount.axisValue (scores (u y) {(q y) with neg:=false}) (access (u y) (R y))) :=
    paired.marks label (neg:=fun _ => false) (.const 0)
  have m1 : Marks Ξ (fun y => axes (u y))
      (fun y => SparseCount.axisValue (scores (u y) {(q y) with neg:=true}) (access (u y) (R y))) :=
    paired.marks label (neg:=fun _ => true) (.const 1)
  have pos : Detect Ξ (fun y => access (u y) (R y) ∈
      SparseCount.above (scores (u y) {(q y) with neg:=false}) univ (s y)) := by
    apply (m0.full bound).congr
    intro y
    simp only [SparseCount.above,mem_filter,mem_univ,true_and,SparseCount.total_score]
    rfl
  have neg : Detect Ξ (fun y => access (u y) (R y) ∈
      SparseCount.above (scores (u y) {(q y) with neg:=true}) univ (s y)) := by
    apply (m1.full bound).congr
    intro y
    simp only [SparseCount.above,mem_filter,mem_univ,true_and,SparseCount.total_score]
    rfl
  apply ((pos.neg).and neg.neg).neg.congr
  intro y
  simp only [outliers,mem_union]
  tauto

end WideJob
end
end BSV2.RAM.Main.Job

