import BSV2.LunaReachGridFrontier
import BSV2.LunaSelectGridTail
import BSV2.LunaEdgesReverse

/-! Split the physical action of each section instruction at its frontier. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM.Gen BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

def normalPlate (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (M : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) : Plate z := fun g o l =>
  if adj then (Row.goodMatrix P β M S).transpose.mulVec (fun i => D g i l) o
  else Row.goodPart P β M S (fun i => D g i l) o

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

def normalAt (z : WideJob p d b) (rev : Bool) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) : Plate z :=
  normalPlate rev z (sectionStep z i hi).plan (betaJ z j)
    (sectionStep z i hi).act (frontier z rev j i) D

def badAt (z : WideJob p d b) (rev : Bool) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) : Plate z :=
  if rev then
    badReverse z (sectionStep z i hi).plan (sectionStep z i hi).act
      (tailMap z (i+1)) (betaJ z j) D
  else
    badForward z (sectionStep z i hi).plan (sectionStep z i hi).act
      (tailMap z (i+1)) (betaJ z j) D

def remaining (z : WideJob p d b) (i : ℕ) (D : Plate z) : Plate z :=
  matrixPlate z (tailMap z i) D

def backAt (z : WideJob p d b) (j i : ℕ) (D : Plate z) : Plate z :=
  maskPlate false (frontier z true j i) (matrixPlate z (tailMap z i).transpose D)

end
end BSV2.RAM.GridRun.Job.WideJob

