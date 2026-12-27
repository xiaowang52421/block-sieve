import BSV2.LunaEdgesAt

/-! A single section instruction splits the remaining action. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open Finset
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

omit [Fact (1<p^(d+1))] in
private theorem splitStep (z : WideJob p d b)
    (s : Row.Step ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (Q : MapAt z) (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z)
    (hD : maskPlate false S D = D) :
    matrixPlate z (Q*s.act) D = badForward z s.plan s.act Q β D +
      matrixPlate z Q (normalPlate false z s.plan β s.act S D) :=
  forward_bad_normal z s.live Q β S D hD

theorem forward_remaining_step (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z)
    (hD : maskPlate false (frontier z false j i) D = D) :
    remaining z i D = badAt z false j i hi D +
      remaining z (i+1) (normalAt z false j i hi D) := by
  unfold remaining
  rw [tailMap_step z i hi]
  exact splitStep z (sectionStep z i hi) (tailMap z (i+1)) (betaJ z j)
    (frontier z false j i) D hD

theorem forward_normal_frontier (z : WideJob p d b) (j i : ℕ)
    (hi : i < (sectionProgram z).length) (D : Plate z) :
    maskPlate false (frontier z false j (i+1)) (normalAt z false j i hi D) =
      normalAt z false j i hi D := by
  unfold normalAt
  rw [frontier_next z false j i hi]
  exact normalPlate_supported z _ _ _ _ _

end
end BSV2.RAM.Main.Job.WideJob
