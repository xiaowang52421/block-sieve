import BSV2.LunaEdgesGridAt
import BSV2.LunaEdgesMono

/-! The first-exit identities on grid plates and their section steps. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM.Gen BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

omit [Fact p.Prime] in
 theorem normalPlate_supported (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (A : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false (Row.advance P β S) (normalPlate false z P β A S D) =
      normalPlate false z P β A S D := by
  funext g o l
  simp only [maskPlate_eval,normalPlate,Bool.false_eq_true,ite_false]
  exact congrFun (Row.good_supported P β A S (fun i => D g i l)) o

omit [Fact p.Prime] in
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

omit [Fact p.Prime] in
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

omit [Fact p.Prime] in
 theorem forward_bad_normal (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) (hD : maskPlate false S D = D) :
    matrixPlate z (Q*A) D =
      badForward z P A Q β D + matrixPlate z Q (normalPlate false z P β A S D) := by
  have hh := first_exit_forward_plate z ha Q β S D
  dsimp only at hh
  rw [hD,normalPlate_supported] at hh
  exact hh

omit [Fact p.Prime] in
 theorem reverse_bad_normal (z : WideJob p d b) {P : AxisPlan z}
    {A : MapAt z} (ha : Row.Supported P A) (Q : MapAt z) (β : ℕ)
    (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false S (matrixPlate z (Q*A).transpose D) =
      maskPlate false S (badReverse z P A Q β D) +
        normalPlate true z P β A S
          (maskPlate false (Row.advance P β S) (matrixPlate z Q.transpose D)) := by
  exact first_exit_reverse_plate z ha Q β S D

omit [Fact p.Prime] in
 theorem matrixPlate_zero (z : WideJob p d b) (A : MapAt z) :
    matrixPlate z A 0 = 0 := by
  funext g o l
  change A.mulVec (0 : Site z → ZMod (p^(d+1))) o = 0
  rw [Matrix.mulVec_zero]
  rfl

omit [Fact p.Prime] in
 theorem maskPlate_zero {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z)) :
    maskPlate neg S (0 : Plate z) = 0 := by
  funext g o l
  simp [maskPlate]

omit [Fact p.Prime] in
 theorem maskPlate_false_empty {z : WideJob p d b} (D : Plate z) :
    maskPlate false ∅ D = 0 := by
  funext g o l
  simp [maskPlate,maskKeep]

omit [Fact p.Prime] in
 theorem bad_mono (z : WideJob p d b) {P : AxisPlan z}
    (hs : P.shear = false) (A Q : MapAt z) (β : ℕ) (D : Plate z) :
    badForward z P A Q β D = 0 ∧ badReverse z P A Q β D = 0 := by
  have ht := abnormal_empty hs β
  constructor
  · simp only [badForward,ht,maskPlate_false_empty,matrixPlate_zero,zero_add]
  · simp only [badReverse,ht,maskPlate_false_empty,matrixPlate_zero,maskPlate_zero,zero_add]

omit [Fact p.Prime] in
 theorem normalAt_frontier (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    maskPlate false (frontier z false j (i+1)) (normalAt z false j i hi D) =
      normalAt z false j i hi D := by
  unfold normalAt
  rw [frontier_next z false j i hi]
  exact normalPlate_supported z _ _ _ _ _

omit [Fact p.Prime] in
 theorem remaining_step (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z)
    (hD : maskPlate false (frontier z false j i) D = D) :
    remaining z i D = badAt z false j i hi D +
      remaining z (i+1) (normalAt z false j i hi D) := by
  unfold remaining
  rw [tailMap_step z i hi]
  exact forward_bad_normal z (sectionStep z i hi).live (tailMap z (i+1))
    (betaJ z j) (frontier z false j i) D hD

omit [Fact p.Prime] in
 theorem backAt_step (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    backAt z j i D =
      maskPlate false (frontier z true j i) (badAt z true j i hi D) +
        normalAt z true j i hi (backAt z j (i+1) D) := by
  have hh := reverse_bad_normal z (sectionStep z i hi).live
    (tailMap z (i+1)) (betaJ z j) (frontier z true j i) D
  rw [← tailMap_step z i hi,← frontier_next z true j i hi] at hh
  exact hh

omit [Fact p.Prime] in
 theorem remaining_end (z : WideJob p d b) (D : Plate z) :
    remaining z (2*clockAt z) D = D := by
  unfold remaining
  rw [tailMap_end,matrixPlate_one]

omit [Fact p.Prime] in
 theorem backAt_end (z : WideJob p d b) (j : ℕ) (D : Plate z) :
    backAt z j (2*clockAt z) D = maskPlate false (frontier z true j (2*clockAt z)) D := by
  unfold backAt
  rw [tailMap_end,Matrix.transpose_one,matrixPlate_one]

end
end BSV2.RAM.GridRun.Job.WideJob



