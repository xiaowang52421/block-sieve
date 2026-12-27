import BSV2.LunaSpaceExit

/-! The masks at entry and exit preserve the long-layer specification. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime] [Fact (1<p^(d+1))]

theorem matrixPlate_full_forward_mask (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    matrixPlate z (intervalAction z false 0 (2*clockAt z))
      (maskPlate false (startSet z false j) (input z false j A)) = output z false j A :=
  (congrArg (matrixPlate z (intervalAction z false 0 (2*clockAt z)))
    (maskPlate_input z j A)).trans (matrixPlate_full z false j A)

theorem matrixPlate_full_reverse_mask (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    maskPlate false (startSet z true j)
      (matrixPlate z (intervalAction z true 0 (2*clockAt z)) (input z true j A)) =
      (z.val.rolled (z.val.applyRow true j A)).relabel (access z) (rank_shift z) :=
  (congrArg (maskPlate false (startSet z true j)) (matrixPlate_full z true j A)).trans
    (maskPlate_output_reverse z j A)

end
end BSV2.RAM.Main.Job.WideJob

