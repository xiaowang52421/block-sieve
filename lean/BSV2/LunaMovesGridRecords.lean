import BSV2.GridRunRequest
import BSV2.LunaSectionGridCapacity
import BSV2.LunaMovesGridTime

/-! The raw records and the charge of a uniform grid request. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice (Mode)
noncomputable section

variable {p d : ℕ} {b : Family p d}

def Records (c : ℕ) (z : WideJob p d b) (v : Request) (m : Mem) :=
  BareSeed (ambient z) ((engine p d b).keys z) ((engine p d b).reference z v.ref)
    ((engine p d b).slice z v.lo v.hi)
    (board (v.board c z.val.n) (axes z) (strideAt z) (points z) (rankAt z)
      (2*clockAt z) v.groups) (strideAt z) (clockAt z) m

def charge (op : Mode) (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b)
    (v : Request) :=
  z.val.cold h + v.groups * op.transform (rankAt z) (ell z.val.n)
    (chargeExponent b) (F.alpha z.val.n) (scores z v) v.width v.band

end
end BSV2.RAM.GridRun.Job.WideJob
