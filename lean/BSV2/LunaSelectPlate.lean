import BSV2.RAMPlateEffect
import BSV2.LunaEdgesPlateExit

/-! Express the selected forward and transpose operators on physical plates. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem portion_forward_plate (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    portion z v false (Coding.strip (rankAt z) S) D =
      maskPlate false S (matrixPlate z (action z v) D) := by
  funext g x l
  by_cases hx : x.1 ∈ S
  · simp [portion,fragment,maskPlate,maskKeep,Row.pick,Coding.strip,matrixPlate,hx]
  · simp [portion,fragment,maskPlate,maskKeep,Row.pick,Coding.strip,hx]

theorem portion_reverse_plate (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    portion z v true (Coding.strip (rankAt z) S) D =
      matrixPlate z (action z v).transpose (maskPlate false S D) := by
  funext g x l
  have h := maskPlate_lane false S D g l
  simp only [Bool.false_eq_true,↓reduceIte] at h
  change (action z v).transpose.mulVec
      (Row.pick (Coding.strip (rankAt z) S) (fun i => D g i l)) x =
    (action z v).transpose.mulVec (fun i => maskPlate false S D g i l) x
  exact congrArg (fun f => (action z v).transpose.mulVec f x) h.symm

end
end BSV2.RAM.Main.Job.WideJob
