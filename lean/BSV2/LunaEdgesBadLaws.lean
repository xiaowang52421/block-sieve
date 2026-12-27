import BSV2.LunaEdgesBad

/-! The exceptional terms and the supported normal term in a Plate step. -/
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

/-- A normal contribution vanishes outside the next frontier. -/
theorem normalPlate_supported (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (A : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false (Row.advance P β S) (normalPlate false z P β A S D) =
      normalPlate false z P β A S D := by
  funext g o l
  simp only [maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false]
  exact congrFun (Row.good_supported P β A S (fun i => D g i l)) o

/-- On the selected input, the forward action splits into its exceptional
    and normal contributions. -/
theorem forward_bad_normal (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) (hD : maskPlate false S D = D) :
    matrixPlate z (Q*A) D =
      badForward z P A Q β D + matrixPlate z Q (normalPlate false z P β A S D) := by
  have hh := first_exit_forward_plate z ha Q β S D
  dsimp only at hh
  rw [hD,normalPlate_supported] at hh
  exact hh

/-- The reverse split retains the input mask on the exceptional term. -/
theorem reverse_bad_normal (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false S (matrixPlate z (Q*A).transpose D) =
      maskPlate false S (badReverse z P A Q β D) +
        normalPlate true z P β A S
          (maskPlate false (Row.advance P β S) (matrixPlate z Q.transpose D)) := by
  exact first_exit_reverse_plate z ha Q β S D

theorem matrixPlate_zero (z : WideJob p d b) (A : MapAt z) :
    matrixPlate z A 0 = 0 := by
  funext g o l
  change A.mulVec (0 : Site z → ZMod (p^(d+1))) o = 0
  rw [Matrix.mulVec_zero]
  rfl

theorem maskPlate_zero {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z)) :
    maskPlate neg S (0 : Plate z) = 0 := by
  funext g o l
  simp [maskPlate]

theorem maskPlate_false_empty {z : WideJob p d b} (D : Plate z) :
    maskPlate false ∅ D = 0 := by
  funext g o l
  simp [maskPlate,maskKeep]

/-- Monomial layers have no exceptional terms in either direction. -/
theorem bad_mono (z : WideJob p d b) {P : AxisPlan z}
    (hs : P.shear = false) (A Q : MapAt z) (β : ℕ) (D : Plate z) :
    badForward z P A Q β D = 0 ∧ badReverse z P A Q β D = 0 := by
  have ht := abnormal_empty hs β
  constructor
  · simp only [badForward,ht,maskPlate_false_empty,matrixPlate_zero,zero_add]
  · simp only [badReverse,ht,maskPlate_false_empty,matrixPlate_zero,maskPlate_zero,zero_add]

end
end BSV2.RAM.Main.Job.WideJob


