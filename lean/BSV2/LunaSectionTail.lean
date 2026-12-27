import BSV2.RAMEdgeEntry
import BSV2.LunaSectionSteps

/-! The remaining matrix after any executed prefix. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.Tensor
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

def tailMap (z : WideJob p d b) (i : ℕ) : MapAt z :=
  intervalExpanded z i (2*clockAt z)

theorem tailMap_end (z : WideJob p d b) : tailMap z (2*clockAt z) = 1 :=
  intervalExpanded_empty z le_rfl

theorem tailMap_step (z : WideJob p d b) (i : ℕ) (hi : i < (sectionProgram z).length) :
    tailMap z i = tailMap z (i+1) * (sectionStep z i hi).act := by
  have ht : i+1 ≤ 2*clockAt z := by rw [← sectionProgram_length]; omega
  calc
    tailMap z i = intervalExpanded z (i+1) (2*clockAt z) * intervalExpanded z i (i+1) :=
      intervalExpanded_join z (Nat.le_succ i) ht
    _ = _ := congrArg (fun A : MapAt z => tailMap z (i+1) * A)
      (sectionStep_act z i hi).symm

theorem tailMap_step_transpose (z : WideJob p d b) (i : ℕ)
    (hi : i < (sectionProgram z).length) :
    (tailMap z i).transpose = (sectionStep z i hi).act.transpose * (tailMap z (i+1)).transpose := by
  rw [tailMap_step z i hi, Matrix.transpose_mul]

theorem tailMap_start (z : WideJob p d b) :
    tailMap z 0 = intervalAction z false 0 (2*clockAt z) := rfl

theorem tailMap_start_transpose (z : WideJob p d b) :
    (tailMap z 0).transpose = intervalAction z true 0 (2*clockAt z) := rfl

theorem action_tailMap (z : WideJob p d b) (v : Request) (i : ℕ)
    (hlo : v.lo = i) (hhi : v.hi = 2*clockAt z) :
    action z v = if v.rev then (tailMap z i).transpose else tailMap z i := by
  calc
    action z v = intervalAction z v.rev v.lo v.hi := (intervalAction_request z v).symm
    _ = _ := by
      rw [hlo,hhi]
      cases v.rev <;> rfl

end
end BSV2.RAM.Main.Job.WideJob
