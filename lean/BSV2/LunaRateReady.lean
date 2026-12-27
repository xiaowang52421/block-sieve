import BSV2.LunaRatePieceProof
import BSV2.LunaRateCapacity

/-! The conditions needed to run a sparse or dense layer on an actual job. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]
noncomputable section

structure ReadyBill (F : Provider (p^(d+1))) (c : ℕ) (z : WideJob p d b) : Prop where
  prime_room : Boundary.slotBits (p^(d+1)) ≤ ell z.val.n
  high : 16000 ≤ ell z.val.n
  alpha : F.alpha z.val.n ≤ 1
  temp : tempAt z ≤ (z.val.n+2)^c
  cap : Capacity F (max c 32+1) 4 z
  charge : ∀ j, sparseJ z j → PieceBound F z j

end
end BSV2.RAM.Main.Job.WideJob
