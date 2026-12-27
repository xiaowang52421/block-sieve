import BSV2.LunaSelectGridSection
import BSV2.GridRunRequest

/-! Remaining grid action after a prefix of the emitted program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM.Gen BSV2.Tensor BSV2.SparseCount BSV2.RAM.Planes
open Finset
open scoped Classical
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
variable {p d : ℕ} {b : Family p d}
noncomputable section

abbrev MapAt (z : WideJob p d b) :=
  Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1)))

abbrev AxisPlan (z : WideJob p d b) := SparseCount.Layer ((engine p d b).grid z)

abbrev Plate (z : WideJob p d b) :=
  Fin z.val.packs → Site z → V (p^(d+1)) z.val.lanes

def matrixPlate (z : WideJob p d b) (M : MapAt z) (D : Plate z) : Plate z :=
  fun g o l => M.mulVec (fun i => D g i l) o

def maskKeep {I : Type} [DecidableEq I] (neg : Bool) (S : Finset I) (x : I) : Prop :=
  if neg then x ∉ S else x ∈ S

instance {I : Type} [DecidableEq I] (neg : Bool) (S : Finset I) (x : I) :
    Decidable (maskKeep neg S x) := by
  unfold maskKeep
  split <;> infer_instance

def maskPlate {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) : Plate z :=
  fun g x => if maskKeep neg S x.1 then D g x else 0

theorem maskPlate_lane {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) (g : Fin z.val.packs) (l : Fin z.val.lanes) :
    (fun x : Site z => maskPlate neg S D g x l) =
      Row.pick (if neg then (Coding.strip (rankAt z) S)ᶜ else Coding.strip (rankAt z) S)
        (fun x => D g x l) := by
  funext x
  cases neg <;> by_cases hx : x.1 ∈ S <;>
    simp [maskPlate, maskKeep, Row.pick, Coding.strip, hx]

theorem maskPlate_eval {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) (g : Fin z.val.packs) (o : Site z) (l : Fin z.val.lanes) :
    maskPlate neg S D g o l =
      Row.pick (if neg then (Coding.strip (rankAt z) S)ᶜ else Coding.strip (rankAt z) S)
        (fun i => D g i l) o :=
  congrFun (maskPlate_lane neg S D g l) o

theorem matrixPlate_one (z : WideJob p d b) (D : Plate z) : matrixPlate z 1 D = D := by
  funext g o l
  change (1 : MapAt z).mulVec (fun i => D g i l) o = D g o l
  rw [Matrix.one_mulVec]

def action (z : WideJob p d b) (v : Request) :=
  oriented v.rev ((ambient z).expandMatrix (Tensor.product (sectionMatrix z v)))

theorem intervalAction_request (z : WideJob p d b) (v : Request) :
    intervalAction z v.rev v.lo v.hi = action z v := rfl

def tailMap (z : WideJob p d b) (i : ℕ) : MapAt z := intervalExpanded z i (2*clockAt z)

theorem tailMap_end (z : WideJob p d b) : tailMap z (2*clockAt z) = 1 :=
  intervalExpanded_empty z le_rfl

theorem tailMap_step (z : WideJob p d b) (i : ℕ) (hi : i < (sectionProgram z).length) :
    tailMap z i = tailMap z (i+1) * (sectionStep z i hi).act := by
  have ht : i+1 ≤ 2*clockAt z := by rw [← sectionProgram_length]; omega
  calc
    tailMap z i = intervalExpanded z (i+1) (2*clockAt z) * intervalExpanded z i (i+1) :=
      intervalExpanded_join z (Nat.le_succ i) ht
    _ = _ := congrArg (fun A : MapAt z => tailMap z (i+1) * A) (sectionStep_act z i hi).symm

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
end BSV2.RAM.GridRun.Job.WideJob
