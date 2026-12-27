import BSV2.LunaEdgesBadLaws
import BSV2.LunaSectionTail
import BSV2.RAMEmitReach

/-! Plate actions along the remaining section and its frontier. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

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
end BSV2.RAM.Main.Job.WideJob

