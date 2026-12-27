import BSV2.LunaSectionGridPadFamily
import BSV2.GridRunFrame

/-! Every index of a nonempty-axis input family is a wide job. Its initial
memory is zero. -/
namespace BSV2.RAM.GridRun
open Polynomial AdjoinRoot Gen Tensor SparseCount
noncomputable section
variable {p d : ℕ} {X : Type} [Fact (1 < p^(d+1))]
  (x : X → Input p d)
  (ps : ∀ i, List (Piece (x i).I (AdjoinRoot (x i).Q))) (C D : ℕ)
  (hs : ∀ i, ((x i).padGrid (ps i)).Size C D)
  (field : Ext (paddedDomain x ps C D hs).scope (fun i => (x i).Q))
  (atlas : Atlas (paddedDomain x ps C D hs).scope (fun i => (x i).keys))
  (tables : LocalTables atlas field ps)

noncomputable def paddedWideJob (hne : ∀ i j, Nonempty ((x i).I j)) (i : X) :
    Job.WideJob p d (paddedFamily x ps C D hs field atlas tables) :=
  ⟨⟨i, 0⟩, by
    change 0 < ((x i).padGrid (ps i)).N
    rw [Input.padGrid_N]
    let : ∀ j, Nonempty ((x i).I j) := hne i
    exact Fintype.card_pos⟩

theorem paddedWideJob_mem (hne : ∀ i j, Nonempty ((x i).I j)) (i : X) :
    (paddedWideJob x ps C D hs field atlas tables hne i).val.m = 0 := rfl

theorem paddedWideJob_data (hne : ∀ i j, Nonempty ((x i).I j)) (i : X) :
    (paddedWideJob x ps C D hs field atlas tables hne i).val.P = (x i).padGrid (ps i) := rfl

end
end BSV2.RAM.GridRun