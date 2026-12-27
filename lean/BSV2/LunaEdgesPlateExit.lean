import BSV2.RAMEdgeNormal
import BSV2.LunaEdgesMono
import BSV2.LunaSpaceMask

/-! Lift the first-exit identities to physical plates. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open Finset
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

/-- Apply the same matrix separately to each pack and lane. -/
def matrixPlate (z : WideJob p d b) (M : MapAt z) (D : Plate z) : Plate z :=
  fun g o l => M.mulVec (fun i => D g i l) o

theorem maskPlate_eval {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) (g : Fin z.val.packs) (o : Site z) (l : Fin z.val.lanes) :
    maskPlate neg S D g o l =
      Row.pick (if neg then (Coding.strip (rankAt z) S)ᶜ else Coding.strip (rankAt z) S)
        (fun i => D g i l) o :=
  congrFun (maskPlate_lane neg S D g l) o

/-- Exceptional inputs and outputs are projected separately before the normal edge action. -/
theorem first_exit_forward_plate (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) :
    let T := abnormal P β
    let Y := Row.advance P β S
    matrixPlate z (Q*A) (maskPlate false S D) =
      matrixPlate z (Q*A) (maskPlate false T (maskPlate false S D)) +
      matrixPlate z Q
        (maskPlate false T (matrixPlate z A (maskPlate true T (maskPlate false S D)))) +
      matrixPlate z Q (maskPlate false Y (normalPlate false z P β A S D)) := by
  dsimp only
  funext g o l
  simp only [matrixPlate,maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply]
  have hh := Row.first_exit_forward_edges ha Q β S (fun i => D g i l)
  dsimp only at hh
  rw [Row.goodMatrix_mulVec] at hh
  exact congrFun hh o

/-- The transpose traverses the same branches in the reverse order. -/
theorem first_exit_reverse_plate (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) :
    let T := abnormal P β
    let Y := Row.advance P β S
    maskPlate false S (matrixPlate z (Q*A).transpose D) =
      maskPlate false S
        (maskPlate false T (matrixPlate z (Q*A).transpose D) +
          maskPlate true T (matrixPlate z A.transpose
            (maskPlate false T (matrixPlate z Q.transpose D)))) +
      normalPlate true z P β A S
        (maskPlate false Y (matrixPlate z Q.transpose D)) := by
  dsimp only
  funext g o l
  simp only [matrixPlate,maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false,ite_true,
    Pi.add_apply]
  exact congrFun (Row.first_exit_reverse_edges ha Q β S (fun i => D g i l)) o

/-- A monomial layer has no exceptional input or output. -/
theorem first_exit_forward_plate_mono (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (hs : P.shear = false) (ha : Row.Supported P A)
    (Q : MapAt z) (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) :
    matrixPlate z (Q*A) (maskPlate false S D) =
      matrixPlate z Q (normalPlate false z P β A S D) := by
  funext g o l
  simp only [matrixPlate,maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false]
  have hh := Row.first_exit_forward_mono hs ha Q β S (fun i => D g i l)
  rw [Row.goodMatrix_mulVec] at hh
  exact congrFun hh o

theorem first_exit_reverse_plate_mono (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (hs : P.shear = false) (ha : Row.Supported P A)
    (Q : MapAt z) (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false S (matrixPlate z (Q*A).transpose D) =
      normalPlate true z P β A S (matrixPlate z Q.transpose D) := by
  funext g o l
  simp only [matrixPlate,maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false,ite_true]
  exact congrFun (Row.first_exit_reverse_mono hs ha Q β S (fun i => D g i l)) o

end
end BSV2.RAM.Main.Job.WideJob

