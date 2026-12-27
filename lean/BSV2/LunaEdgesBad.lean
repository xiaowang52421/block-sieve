import BSV2.LunaEdgesPlateExit

/-! The two exceptional contributions in a physical first-exit step. -/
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

def badForward (z : WideJob p d b) (P : AxisPlan z) (A Q : MapAt z)
    (β : ℕ) (D : Plate z) : Plate z :=
  let T := abnormal P β
  matrixPlate z (Q*A) (maskPlate false T D) +
    matrixPlate z Q (maskPlate false T (matrixPlate z A (maskPlate true T D)))

def badReverse (z : WideJob p d b) (P : AxisPlan z) (A Q : MapAt z)
    (β : ℕ) (D : Plate z) : Plate z :=
  let T := abnormal P β
  maskPlate false T (matrixPlate z (Q*A).transpose D) +
    maskPlate true T (matrixPlate z A.transpose
      (maskPlate false T (matrixPlate z Q.transpose D)))

end
end BSV2.RAM.Main.Job.WideJob

