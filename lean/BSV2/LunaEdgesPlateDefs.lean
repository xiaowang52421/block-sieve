import BSV2.LunaSpaceScatter
import BSV2.LunaEdgesReverse

/-! The nested edge scan on complete physical plates. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open BSV2.SparseCount
open Finset
open scoped Classical
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

/-- One edge contribution, with the two coordinates interchanged in the
    reverse direction. -/
def edgePlateStep (adj : Bool) (z : WideJob p d b)
    (M : Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (D : Plate z) (x y : AddressAt z) (r k : Fin (rankAt z)) : Plate z :=
  if adj then scatter z (y,r) (x,k) (M (y,r) (x,k)) D
  else scatter z (x,k) (y,r) (M (y,r) (x,k)) D

/-- Sum the accepted code and coordinate pairs for each selected address. -/
def edgePlateSum (adj : Bool) (z : WideJob p d b)
    (P : Layer ((engine p d b).grid z)) (β : ℕ)
    (M : Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1))))
    (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  ∑ a : Fin (points z), if (code z).symm a ∈ S then
    ∑ w : Fin ((axes z+1)^β), if codeDecode w ∈ choices P β ((code z).symm a) then
      ∑ r : Fin (rankAt z), ∑ k : Fin (rankAt z),
        edgePlateStep adj z M D ((code z).symm a)
          (next P ((code z).symm a) (codeDecode w)) r k
      else 0
    else 0

end
end BSV2.RAM.Main.Job.WideJob

