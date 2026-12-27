import BSV2.LunaSectionGridPlateLayout

/-! Cropping a routed tray gives the corresponding action on physical lanes. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def fragment (z : WideJob p d b) (v : Request) (adj : Bool)
    (g : Site z → ZMod (p^(d+1))) (T : Finset (Site z)) :=
  if adj then (action z v).transpose.mulVec (Row.pick T g)
  else Row.pick T ((action z v).mulVec g)

def portion (z : WideJob p d b) (v : Request) (adj : Bool)
    (T : Finset (Site z)) (D : Plate z) : Plate z :=
  fun g x l => fragment z v adj (fun y => D g y l) T x

theorem AtScale.contract (e : AtScale z v β i) (h : FitsTray z v β)
    (adj : Bool) (D : Plate z) :
    shrink h (e.routed adj (stretch β v D)) = portion z v adj (targets z v β i) D := by
  funext g x l
  have a := congrFun (shrink_stretch h D) g
  have eq : Slice.lane (stretch β v D (pindex h g).divNat) (pindex h g).modNat l =
      fun y => D g y l := funext fun y => congrFun (congrFun a y) l
  have h₁ := e.routed_lane adj (stretch β v D) (pindex h g).divNat (pindex h g).modNat l
  rw [eq] at h₁
  exact congrFun h₁ x

end
end BSV2.RAM.GridRun.Job.WideJob