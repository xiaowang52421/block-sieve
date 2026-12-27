import BSV2.GridRunFinite
import BSV2.LunaScaleGridUnpadBatch
import BSV2.LunaSelectGridEmptyTables
import BSV2.LunaSectionGridPadFamilyJob
import BSV2.LunaSectionGridPadPiecesBounds

/-! An unpadded family of local tensor operations. The same layout covers no axes and no layers. Singleton padding preserves each address and all base-ring coordinates. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

open Job Job.WideJob SparseCount Tensor.Padding
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open Tensor (Piece pieces1)
variable {p d : ℕ}

abbrev Layers (x : Input p d) := List (Piece x.I (AdjoinRoot x.Q))
abbrev Coordinates (x : Input p d) := Address x.I × Fin x.U
abbrev Batch (x : Input p d) := Fin x.r → Coordinates x → ZMod (p^(d+1))

def Common (x : Input p d) (rev : Bool) (D : Batch x) : Prop :=
  rev = false → ∀ i o, o.1 ∉ x.support → D i o = 0

/-- All effectivity assumptions are on the original local description. -/
structure Original (p d : ℕ) where
  index : Type
  data : index → Input p d
  ops : ∀ i, Layers (data i)
  positive : ∀ i j, Nonempty ((data i).I j)
  C : ℕ
  D : ℕ
  size : ∀ i, ((data i).padGrid (pieces1 (ops i))).Size C D
  field : Ext (paddedDomain data (fun i => pieces1 (ops i)) C D size).scope
    (fun i => (data i).Q)
  atlas : Atlas (paddedDomain data (fun i => pieces1 (ops i)) C D size).scope
    (fun i => (data i).keys)
  tables : LocalTables atlas field ops

namespace Original
variable [Fact (1 < p^(d+1))] (A : Original p d)

def family : Family p d :=
  paddedFamily A.data (fun i => pieces1 (A.ops i)) A.C A.D A.size A.field A.atlas A.tables.pieces1

def job (i : A.index) : WideJob p d A.family :=
  paddedWideJob A.data (fun i => pieces1 (A.ops i)) A.C A.D A.size A.field A.atlas
    A.tables.pieces1 A.positive i

def liftSite (i : A.index) (o : Coordinates (A.data i)) : Site (A.job i) :=
  (liftPoint o.1,o.2)

def lowerSite (i : A.index) (o : Site (A.job i)) : Coordinates (A.data i) :=
  (lowerPoint (padded_cover (A.data i).G) o.1,o.2)

theorem lower_lift_site (i : A.index) (o : Coordinates (A.data i)) :
    A.lowerSite i (A.liftSite i o) = o :=
  Prod.ext (lower_lift _ _) rfl

theorem support_iff (i : A.index) (o : Site (A.job i)) :
    o.1 ∈ (A.job i).val.P.support ↔ (A.lowerSite i o).1 ∈ (A.data i).support :=
  Input.padGrid_mem_support (A.data i) (pieces1 (A.ops i)) o.1

def pull (i : A.index) (D : Batch (A.data i)) : Arrays (A.job i) :=
  fun j o => D j (A.lowerSite i o)

theorem pull_supported (i : A.index) {rev : Bool} {D : Batch (A.data i)}
    (h : Common (A.data i) rev D) : supported (A.job i) rev (A.pull i D) :=
  fun hr j o ho => h hr j _ (fun he => ho ((A.support_iff i o).mpr he))

end Original

end

end BSV2.RAM.GridRun
