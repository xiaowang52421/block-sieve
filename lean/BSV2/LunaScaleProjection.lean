import BSV2.LunaEdgesAt
import BSV2.LunaSpaceProject

/-! The full forward and projected reverse actions agree with the stored rows. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]

theorem remaining_input (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    remaining z 0 (input z false j A) = output z false j A := by
  unfold remaining
  rw [tailMap_start]
  exact matrixPlate_full z false j A

theorem remaining_input_mask (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    remaining z 0 (maskPlate false (startSet z false j) (input z false j A)) =
      output z false j A := by
  unfold remaining
  rw [tailMap_start]
  exact matrixPlate_full_forward_mask z j A

theorem backAt_input (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    backAt z j 0 (input z true j A) =
      (z.val.rolled (z.val.applyRow true j A)).relabel (access z) (rank_shift z) := by
  unfold backAt
  rw [frontier_zero, tailMap_start_transpose]
  exact matrixPlate_full_reverse_mask z j A

theorem backAt_input_mask (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    backAt z j 0 (input z true j A) =
      maskPlate false (startSet z true j) (output z true j A) := by
  rw [backAt_input, maskPlate_output_reverse]

end
end BSV2.RAM.Main.Job.WideJob
