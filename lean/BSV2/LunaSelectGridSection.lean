import BSV2.LunaSelectGridEngine
import BSV2.LunaSectionList
import BSV2.LunaSectionAbstract
import BSV2.LunaSectionSchedule

/-! The emitted program and its intervals in execution order. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.Sync BSV2.Tensor
open BSV2.RAM.Main.Job.WideJob
  (section_split_list section_chain_empty section_chain_single section_chain_full
   section_expand_empty section_sync_even section_sync_odd)
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
noncomputable section
variable {p d : ℕ} {b : Family p d}

def sectionProgram (z : WideJob p d b) := (engine p d b).list z

theorem sectionProgram_length (z : WideJob p d b) :
    (sectionProgram z).length = 2*clockAt z :=
  synchronize_len _ _

def sectionStep (z : WideJob p d b) (j : ℕ) (hj : j < (sectionProgram z).length) :=
  Tensor.emit (ambient z) ((sectionProgram z)[j])

theorem sectionPiece_even (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionProgram z)[2*j]'(by rw [sectionProgram_length]; omega) =
      .mono (fun i => (((engine p d b).ticks z i j)).asMono) :=
  section_sync_even ((engine p d b).ticks z) (clockAt z) j hj

theorem sectionPiece_odd (z : WideJob p d b) (j : ℕ) (hj : j < clockAt z) :
    (sectionProgram z)[2*j+1]'(by rw [sectionProgram_length]; omega) =
      .shear (fun i => (((engine p d b).ticks z i j)).combine.paired) :=
  section_sync_odd ((engine p d b).ticks z) (clockAt z) j hj

def intervalFamily (z : WideJob p d b) (a c : ℕ) :=
  Tensor.chain (sectionOf a c ((engine p d b).list z))

def intervalExpanded (z : WideJob p d b) (a c : ℕ) :=
  (ambient z).expandMatrix (Tensor.product (intervalFamily z a c))

def intervalAction (z : WideJob p d b) (rev : Bool) (a c : ℕ) :=
  oriented rev (intervalExpanded z a c)

theorem intervalFamily_join (z : WideJob p d b) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) (i) :
    intervalFamily z a c i = intervalFamily z t c i * intervalFamily z a t i := by
  unfold intervalFamily
  rw [section_split_list _ hat htc, Sync.chain_append]

theorem intervalExpanded_join (z : WideJob p d b) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) :
    intervalExpanded z a c = intervalExpanded z t c * intervalExpanded z a t := by
  have hf : intervalFamily z a c =
      fun i => intervalFamily z t c i * intervalFamily z a t i :=
    funext (intervalFamily_join z hat htc)
  unfold intervalExpanded
  rw [hf, Tensor.product_mul, PowerVec.expand_mul]

theorem intervalAction_join (z : WideJob p d b) (rev : Bool) {a t c : ℕ}
    (hat : a ≤ t) (htc : t ≤ c) :
    intervalAction z rev a c =
      if rev then intervalAction z rev a t * intervalAction z rev t c
      else intervalAction z rev t c * intervalAction z rev a t := by
  cases rev
  · exact intervalExpanded_join z hat htc
  · change (intervalExpanded z a c).transpose =
      (intervalExpanded z a t).transpose * (intervalExpanded z t c).transpose
    rw [intervalExpanded_join z hat htc, Matrix.transpose_mul]

theorem intervalAction_transpose (z : WideJob p d b) (rev : Bool) (a c : ℕ) :
    intervalAction z (!rev) a c = (intervalAction z rev a c).transpose := by
  cases rev <;> simp [intervalAction, oriented]

theorem intervalFamily_empty (z : WideJob p d b) {a c : ℕ} (h : c ≤ a) :
    intervalFamily z a c = fun _ => 1 := by
  exact section_chain_empty ((engine p d b).list z) h

theorem intervalExpanded_empty (z : WideJob p d b) {a c : ℕ} (h : c ≤ a) :
    intervalExpanded z a c = 1 := by
  exact section_expand_empty (ambient z) ((engine p d b).list z) h

theorem intervalAction_empty (z : WideJob p d b) (rev : Bool) {a c : ℕ} (h : c ≤ a) :
    intervalAction z rev a c = 1 := by
  rw [intervalAction, intervalExpanded_empty z h]
  cases rev <;> simp [oriented]

theorem intervalFamily_single (z : WideJob p d b) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalFamily z a (a+1) = Tensor.factors (((engine p d b).list z)[a]) := by
  exact section_chain_single ((engine p d b).list z) a ha

theorem intervalExpanded_single (z : WideJob p d b) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalExpanded z a (a+1) =
      (ambient z).expandMatrix (Tensor.product (Tensor.factors (((engine p d b).list z)[a]))) := by
  rw [intervalExpanded, intervalFamily_single z a ha]

theorem intervalAction_single (z : WideJob p d b) (rev : Bool) (a : ℕ)
    (ha : a < ((engine p d b).list z).length) :
    intervalAction z rev a (a+1) =
      oriented rev ((ambient z).expandMatrix
        (Tensor.product (Tensor.factors (((engine p d b).list z)[a])))) := by
  rw [intervalAction, intervalExpanded_single z a ha]

theorem intervalFamily_full (z : WideJob p d b) :
    intervalFamily z 0 (2*clockAt z) = (engine p d b).factors z := by
  exact section_chain_full ((engine p d b).list z) (2*clockAt z) (synchronize_len _ _)

theorem intervalAction_full (z : WideJob p d b) (rev : Bool) :
    intervalAction z rev 0 (2*clockAt z) =
      oriented rev ((ambient z).expandMatrix (Tensor.product ((engine p d b).factors z))) := by
  rw [intervalAction, intervalExpanded, intervalFamily_full]

theorem sectionStep_act (z : WideJob p d b) (j : ℕ)
    (hj : j < (sectionProgram z).length) :
    (sectionStep z j hj).act = intervalExpanded z j (j+1) := by
  unfold sectionStep
  rw [Tensor.emit_act, intervalExpanded_single z j hj]
  rfl

def evenStep (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :=
  sectionStep z (2*r) (by rw [sectionProgram_length]; omega)

def oddStep (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :=
  sectionStep z (2*r+1) (by rw [sectionProgram_length]; omega)

end
end BSV2.RAM.GridRun.Job.WideJob
