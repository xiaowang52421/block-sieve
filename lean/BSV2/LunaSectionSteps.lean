import BSV2.LunaSectionMatrix
import BSV2.LunaSectionSchedule

/-! The steps are the actual emitted pieces, with their validity and
support certificates. Their composite is the expanded interval matrix. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Gen
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

noncomputable section

def sectionProgram (z : WideJob p d b) := (engine p d b).list z

theorem sectionProgram_length (z : WideJob p d b) :
    (sectionProgram z).length = 2*clockAt z :=
  Sync.synchronize_len _ _

def sectionStep (z : WideJob p d b) (j : ℕ) (hj : j < (sectionProgram z).length) :=
  Tensor.emit (ambient z) ((sectionProgram z)[j])

def sectionSteps (z : WideJob p d b) (a c : ℕ) :=
  (sectionOf a c (sectionProgram z)).map (Tensor.emit (ambient z))

theorem sectionSteps_join (z : WideJob p d b) {a t c : ℕ} (hat : a≤t) (htc : t≤c) :
    sectionSteps z a c = sectionSteps z a t ++ sectionSteps z t c := by
  unfold sectionSteps
  rw [section_split_list _ hat htc, List.map_append]

theorem sectionSteps_composite (z : WideJob p d b) (a c : ℕ) :
    Row.composite (sectionSteps z a c) = intervalExpanded z a c :=
  Tensor.composite_eq (ambient z) _

theorem sectionPiece_even (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionProgram z)[2*j]'(by rw [sectionProgram_length]; omega) =
      .mono (fun i => (((engine p d b).ticks z i j)).asMono) :=
  section_sync_even ((engine p d b).ticks z) (clockAt z) j hj

theorem sectionPiece_odd (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionProgram z)[2*j+1]'(by rw [sectionProgram_length]; omega) =
      .shear (fun i => (((engine p d b).ticks z i j)).combine.paired) :=
  section_sync_odd ((engine p d b).ticks z) (clockAt z) j hj

theorem sectionStep_act (z : WideJob p d b) (j : ℕ)
    (hj : j < (sectionProgram z).length) :
    (sectionStep z j hj).act = intervalExpanded z j (j+1) := by
  unfold sectionStep
  rw [Tensor.emit_act, intervalExpanded_single z j hj]
  rfl

theorem sectionStep_reference (z : WideJob p d b) (v : Request)
    (hv : v.ref < clockAt z) (hn : v.neg = false) :
    (sectionStep z (2*v.ref+1) (by rw [sectionProgram_length]; omega)).plan.w = scores z v := by
  unfold sectionStep
  rw [sectionPiece_odd z v.ref hv]
  unfold scores
  rw [hn]
  rfl

theorem sectionReference_balanced (z : WideJob p d b) (v : Request) :
    SparseCount.Balanced (scores z v) := by
  exact SparseCount.signed_balanced _ (Grid.Score.centered _) v.neg

theorem sectionReference_weights (z : WideJob p d b) (v : Request) :
    (Tensor.pairPlan (Grid.Clock.pairs
      (Grid.Clock.Mirror.orient v.neg ((engine p d b).reference z v.ref)))).w = scores z v :=
  Grid.Clock.Mirror.signs_orient v.neg _

end
end BSV2.RAM.Main.Job.WideJob
