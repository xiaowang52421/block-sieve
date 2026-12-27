import BSV2.LunaMovesGridRangeArithmetic
import BSV2.RAMImage

/-! A packed word uses at most q times the height in bits. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Boundary BSV2.RAM
noncomputable section

theorem packed_lt_height (q n : ℕ) (hq : 2 ≤ q)
    (v : Planes.V q (Boundary.lanes q (H n))) : Planes.encode v < 2 ^ (q * H n) :=
  (Planes.bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left q (lanes_height_all q n hq)))

end
end BSV2.RAM.GridRun.Job.WideJob
