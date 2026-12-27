import BSV2.LunaSectionGridSheetRavel

/-! Pairing stacked rows in physical site coordinates. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
open RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {J : ℕ}

def blockPair (X Y : Blocks z v J) (g : Fin v.groups) (l : Fin z.val.lanes) :=
  ∑ t, BSV2.pairing (Slice.lane (X t) g l) (Slice.lane (Y t) g l)

theorem pair_sites (X Y : Blocks z v J) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair X Y g l = ∑ x : Site z, ∑ t, X t g x l * Y t g x l :=
  sum_comm

end
end BSV2.RAM.GridRun.Job.WideJob