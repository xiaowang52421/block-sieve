import BSV2.LunaScaleGridScatter
import BSV2.LunaSelectGridEnumCore

/-! Contributions of a pair of grid addresses to a physical plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.RAM.Gen BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}

def edgePlateStep (adj : Bool) (z : WideJob p d b)
    (M : MapAt z) (D : Plate z) (x y : AddressAt z) (r k : Fin (rankAt z)) : Plate z :=
  if adj then scatter z (y,r) (x,k) (M (y,r) (x,k)) D
  else scatter z (x,k) (y,r) (M (y,r) (x,k)) D

def edgePlateSum (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (M : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  ∑ a : Fin (points z), if (code z).symm a ∈ S then
    ∑ w : Fin (moveCount z β), if codeDecode w ∈ choices P β ((code z).symm a) then
      ∑ r : Fin (rankAt z), ∑ k : Fin (rankAt z),
        edgePlateStep adj z M D ((code z).symm a)
          (next P ((code z).symm a) (codeDecode w)) r k
      else 0
    else 0

end
end BSV2.RAM.GridRun.Job.WideJob
