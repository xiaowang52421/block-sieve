import BSV2.LunaSelectPlate

/-! Restrictions of selected plate operators and repeated address masks. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

omit [Fact (1<p^(d+1))] in
theorem maskPlate_idem (z : WideJob p d b) (neg : Bool)
    (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate neg S (maskPlate neg S D) = maskPlate neg S D := by
  classical
  funext g x l
  by_cases hx : maskKeep neg S x.1 <;> simp [maskPlate, hx]

def clip (z : WideJob p d b) (v : Request) (adj : Bool)
    (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  portion z v adj (Coding.strip (rankAt z) S) D

theorem clip_forward (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    clip z v false S D = maskPlate false S (matrixPlate z (action z v) D) :=
  portion_forward_plate z v S D

theorem clip_reverse (z : WideJob p d b) (v : Request)
    (S : Finset (AddressAt z)) (D : Plate z) :
    clip z v true S D = matrixPlate z (action z v).transpose (maskPlate false S D) :=
  portion_reverse_plate z v S D

end
end BSV2.RAM.Main.Job.WideJob
