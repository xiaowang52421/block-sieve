import BSV2.LunaEdgesAt
import BSV2.LunaSectionMono

/-! The remaining action splits at each instruction. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]


omit [Fact (1<p^(d+1))] in
theorem forward_step_aux (z : WideJob p d b)
    (t : Row.Step ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (Q : MapAt z) (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z)
    (hD : maskPlate false S D = D) :
    matrixPlate z (Q*t.act) D =
      badForward z t.plan t.act Q β D + matrixPlate z Q (normalPlate false z t.plan β t.act S D) :=
  forward_bad_normal z t.live Q β S D hD

omit [Fact (1<p^(d+1))] in
theorem reverse_step_aux (z : WideJob p d b)
    (t : Row.Step ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (Q : MapAt z) (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) :
    maskPlate false S (matrixPlate z (Q*t.act).transpose D) =
      maskPlate false S (badReverse z t.plan t.act Q β D) +
        normalPlate true z t.plan β t.act S
          (maskPlate false (Row.advance t.plan β S) (matrixPlate z Q.transpose D)) :=
  reverse_bad_normal z t.live Q β S D
theorem normalAt_frontier (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    maskPlate false (frontier z false j (i+1)) (normalAt z false j i hi D) =
      normalAt z false j i hi D := by
  unfold normalAt
  rw [frontier_next z false j i hi]
  exact normalPlate_supported z _ _ _ _ _

theorem remaining_step (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z)
    (hD : maskPlate false (frontier z false j i) D = D) :
    remaining z i D = badAt z false j i hi D +
      remaining z (i+1) (normalAt z false j i hi D) := by
  have hh := forward_step_aux z (sectionStep z i hi)
    (tailMap z (i+1)) (betaJ z j) (frontier z false j i) D hD
  unfold remaining
  rw [tailMap_step z i hi]
  exact hh

theorem backAt_step (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    backAt z j i D =
      maskPlate false (frontier z true j i) (badAt z true j i hi D) +
        normalAt z true j i hi (backAt z j (i+1) D) := by
  have hh := reverse_step_aux z (sectionStep z i hi)
    (tailMap z (i+1)) (betaJ z j) (frontier z true j i) D
  rw [← tailMap_step z i hi,← frontier_next z true j i hi] at hh
  exact hh

omit [Fact (1<p^(d+1))] in
theorem matrixPlate_one (z : WideJob p d b) (D : Plate z) :
    matrixPlate z 1 D = D := by
  funext g o l
  change (1 : MapAt z).mulVec (fun i => D g i l) o = D g o l
  rw [Matrix.one_mulVec]

theorem remaining_end (z : WideJob p d b) (D : Plate z) :
    remaining z (2*clockAt z) D = D := by
  unfold remaining
  rw [tailMap_end,matrixPlate_one]

theorem backAt_end (z : WideJob p d b) (j : ℕ) (D : Plate z) :
    backAt z j (2*clockAt z) D = maskPlate false (frontier z true j (2*clockAt z)) D := by
  unfold backAt
  rw [tailMap_end,Matrix.transpose_one,matrixPlate_one]

end
end BSV2.RAM.Main.Job.WideJob








