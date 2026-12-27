import BSV2.LunaSectionGridPadInput
import BSV2.LunaReachGridPadding

/-! The synchronized program on the padded input has the same tensor
entries at the corresponding original addresses. -/
namespace BSV2.RAM.GridRun.Input
open Polynomial AdjoinRoot BSV2.Tensor BSV2.Tensor.Padding BSV2.SparseCount BSV2.Sync
noncomputable section
variable {p d : ℕ}

theorem padGrid_product (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (y z : Address (x.padGrid ps).I) :
    product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks)) y z =
      product (chain ps) (lowerPoint (padded_cover x.G) y) (lowerPoint (padded_cover x.G) z) := by
  change product (chain (synchronize (pieceSchedule (ps.map (padPiece (G:=padded x.G))))
    ps.length)) y z = _
  simpa only [List.length_map] using synchronize_padded_product (padded_cover x.G) ps y z

end
end BSV2.RAM.GridRun.Input
