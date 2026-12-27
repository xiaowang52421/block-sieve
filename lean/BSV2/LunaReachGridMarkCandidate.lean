import BSV2.LunaReachGridMarkDetect
import BSV2.LunaReachGridMarkStore
import BSV2.LunaSelectGridEnumCore

/-! Test a candidate and mark its destination exactly when it is visited. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc s : X → ℕ} {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
variable {a : ∀ y, Fin (points (u y))} {w : ∀ y, Fin (moveCount (u y) (s y))}

theorem MarksSet.candidate (A : Enumeration Γ u P M s)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Frozen Γ (fun y => (a y).val)) (hw : Frozen Γ (fun y => (w y).val))
    (hd : Frozen Γ dst) (hl : Frozen Γ loc)
    (bound : ∀ y, dst y + points (u y) ≤ loc y) :
    MarksSet Γ u dst loc (fun _ => 0) (fun y =>
      if visits (u y) (P y) (s y) (a y) (w y) then {moved (u y) (P y) (s y) (a y) (w y)} else ∅) := by
  have h : MarksSet Γ u dst loc (fun y => if visits (u y) (P y) (s y) (a y) (w y) then 0 else 0)
      (fun y => if visits (u y) (P y) (s y) (a y) (w y) then {moved (u y) (P y) (s y) (a y) (w y)} else ∅) := by
    refine MarksSet.detect (A.test (.refl Γ) a w ha hw) hl bound ?_
    intro Y Δ f v G ok
    have hc : Wide Δ (fun y => (code (u (f y)) (moved (u (f y)) (P (f y)) (s (f y)) (a (f y)) (w (f y)))).val) :=
      ((point_count (u:=fun y => u (f y)) (t.trans v)).num.wide).mono fun y =>
        (code (u (f y)) (moved (u (f y)) (P (f y)) (s (f y)) (a (f y)) (w (f y)))).isLt.le
    refine MarksSet.bind (A.dest v (fun y => a (f y)) (fun y => w (f y))
      (ha.scope v) (hw.scope v) ok) (hl.scope v) (fun y => bound (f y)) hc ?_
    intro Z Θ g r _ read
    exact MarksSet.singleton (hd.scope (v.trans r)) read
  simpa only [ite_self] using h

end
end BSV2.RAM.GridRun.Job.WideJob

