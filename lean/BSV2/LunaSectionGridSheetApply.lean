import BSV2.LunaSectionGridSheetLayouts
import BSV2.LunaEdgesGridSheetEntry

/-! The selected coefficient table acts in both directions on stacked rows. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
open RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def mixedFee (z : WideJob p d b) (v : Request) (β i K R : ℕ) :=
  Mixer.fee (points z) K R v.groups (rankAt z) (enabled z v β i).card

namespace AtScale

def release (e : AtScale z v β i) (D : StripeData z v (columns z v)) :
    StripeData z v (blockCount z v β) :=
  Mixer.mix (enabled z v β i) e.coefficientsAt D

def injectRows (e : AtScale z v β i) (D : StripeData z v (blockCount z v β)) :
    StripeData z v (columns z v) :=
  Mixer.mix (enabled z v β i) (fun j r k => e.coefficientsAt j k r) D

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob