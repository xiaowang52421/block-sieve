import BSV2.LunaSectionGridPadBounds
import BSV2.LunaReachGridFamily
import BSV2.LunaScaleGridTables

/-! A uniformly visible family of original local tables supplies the padded
physical family. The polynomial extension and its basis are unchanged. -/
namespace BSV2.RAM.GridRun
open Polynomial AdjoinRoot Gen Tensor SparseCount
noncomputable section
variable {p d : ℕ} {X : Type}

noncomputable def paddedDomain (x : X → Input p d)
    (ps : ∀ i, List (Piece (x i).I (AdjoinRoot (x i).Q))) (C D : ℕ)
    (hs : ∀ i, ((x i).padGrid (ps i)).Size C D) : Domain p d where
  Index := X
  data i := (x i).padGrid (ps i)
  C := C
  D := D
  size := hs

theorem paddedDomain_data (x : X → Input p d)
    (ps : ∀ i, List (Piece (x i).I (AdjoinRoot (x i).Q))) (C D : ℕ)
    (hs : ∀ i, ((x i).padGrid (ps i)).Size C D) (i : X) :
    (paddedDomain x ps C D hs).data i = (x i).padGrid (ps i) := rfl

variable (x : X → Input p d)
  (ps : ∀ i, List (Piece (x i).I (AdjoinRoot (x i).Q))) (C D : ℕ)
  (hs : ∀ i, ((x i).padGrid (ps i)).Size C D)
  (field : Ext (paddedDomain x ps C D hs).scope (fun i => (x i).Q))
  (atlas : Atlas (paddedDomain x ps C D hs).scope (fun i => (x i).keys))
  (tables : LocalTables atlas field ps)
  [Fact (1 < p^(d+1))]

noncomputable def paddedFamily : Family p d :=
  listFamily (paddedDomain x ps C D hs) field (Gen.paddedAtlas atlas)
    (Gen.paddedPieces ps) tables.pad
    (fun _ => (List.length_map ..).symm)
    (fun _ => rfl)

theorem paddedFamily_data (i : X) :
    (paddedFamily x ps C D hs field atlas tables).data i = (x i).padGrid (ps i) := rfl

theorem paddedFamily_basis (i : X) :
    (paddedFamily x ps C D hs field atlas tables).field.basis i = field.basis i := rfl

end
end BSV2.RAM.GridRun