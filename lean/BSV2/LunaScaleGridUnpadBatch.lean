import BSV2.LunaScaleGridUnpadAction

/-! The same change of addresses works independently for each logical
right-hand side. -/
namespace BSV2.RAM.GridRun.Input
open Polynomial AdjoinRoot BSV2.Tensor BSV2.Tensor.Padding BSV2.SparseCount BSV2.Sync
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
noncomputable section
variable {p d r : ℕ}

theorem padGrid_action_batch (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (W : PowerVec (ZMod (p^(d+1))) (AdjoinRoot x.Q) x.U) (rev : Bool)
    (v : Fin r → Address x.I × Fin x.U → ZMod (p^(d+1))) :
    (fun i => (oriented rev (W.expandMatrix
      (product (chain (synchronize (x.padGrid ps).tape (x.padGrid ps).ticks))))).mulVec
        (fun z => v i (lowerPoint (padded_cover x.G) z.1,z.2))) =
      (fun i y => (oriented rev (W.expandMatrix (product (chain ps)))).mulVec (v i)
        (lowerPoint (padded_cover x.G) y.1,y.2)) := by
  funext i y
  exact padGrid_action x ps W rev (v i) y

end
end BSV2.RAM.GridRun.Input
