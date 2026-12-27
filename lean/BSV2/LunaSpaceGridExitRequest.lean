import BSV2.LunaSpaceGridTourSigns
import BSV2.LunaSectionGridSelectOutliers
import BSV2.LunaSelectGridSteps
import BSV2.LunaSelectGridTail

/-! An interval projection reserves the same workspace as a full scale pass. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.RAM.Gen
noncomputable section
variable {p d : ℕ} {b : Family p d}

def projectRequest (z : WideJob p d b) (loc lo hi ref : ℕ) (rev : Bool) : Request :=
  ⟨loc+(z.val.n+2)^(passExponent b),lo,hi,ref,0,0,0,false,false,rev⟩

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {loc lo hi ref : X → ℕ}

theorem project_request (rev : Bool)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hl : Frozen Γ loc) (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref) :
    Express Γ (fun y => projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) := by
  refine ⟨?_,ha,hb,hr,.const 0,.const 0,.const 0,.const 0,.const 0,.const rev.toNat⟩
  intro Y Δ f v
  exact (hl v).add (Slice.powQuick
    (((((input_size b).scope (t.trans v)).num).add (.const 2))) (passExponent b))

theorem project_tail (z : WideJob p d b) (loc i r : ℕ) (rev : Bool) :
    action z (projectRequest z loc i (2*clockAt z) r rev) =
      if rev then (tailMap z i).transpose else tailMap z i :=
  action_tailMap z _ i rfl rfl

theorem project_single (z : WideJob p d b) (loc i r : ℕ)
    (hi : i < (sectionProgram z).length) :
    action z (projectRequest z loc i (i+1) r false) = (sectionStep z i hi).act :=
  (sectionStep_act z i hi).symm

theorem project_outliers (z : WideJob p d b) (loc lo hi r β : ℕ)
    (rev : Bool) (hr : r < clockAt z) :
    outliers z (projectRequest z loc lo hi r rev) β =
      SparseCount.abnormal (sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)).plan β := by
  rw [outliers_eq_abnormal,sectionStep_odd_plan z r hr]
  rfl

end
end BSV2.RAM.GridRun.Job.WideJob
