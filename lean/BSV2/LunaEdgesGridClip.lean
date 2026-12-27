import BSV2.LunaEdgesGridLaws
import BSV2.LunaSectionGridPlateEffect

/-! Express a selected request as a projection before or after its matrix action. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem maskPlate_idem (z : WideJob p d b) (neg : Bool)
    (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate neg S (maskPlate neg S D) = maskPlate neg S D := by
  funext g x l
  by_cases hx : maskKeep neg S x.1 <;> simp [maskPlate,hx]

def clip (z : WideJob p d b) (v : Request) (adj : Bool)
    (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  portion z v adj (Coding.strip (rankAt z) S) D

theorem clip_forward (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    clip z v false S D = maskPlate false S (matrixPlate z (action z v) D) := by
  funext g x l
  by_cases hx : x.1 ∈ S
  · simp [clip,portion,fragment,maskPlate,maskKeep,Row.pick,Coding.strip,matrixPlate,hx]
  · simp [clip,portion,fragment,maskPlate,maskKeep,Row.pick,Coding.strip,hx]

theorem clip_reverse (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    clip z v true S D = matrixPlate z (action z v).transpose (maskPlate false S D) := by
  funext g x l
  have h := maskPlate_lane false S D g l
  simp only [Bool.false_eq_true,↓reduceIte] at h
  change (action z v).transpose.mulVec
      (Row.pick (Coding.strip (rankAt z) S) (fun i => D g i l)) x =
    (action z v).transpose.mulVec (fun i => maskPlate false S D g i l) x
  exact congrArg (fun f => (action z v).transpose.mulVec f x) h.symm

end
end BSV2.RAM.GridRun.Job.WideJob

