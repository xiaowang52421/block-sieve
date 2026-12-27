import BSV2.LunaSectionGridInputAxes
import BSV2.LunaScaleGridArity
import BSV2.LunaScaleGenericPiece
import BSV2.LunaReachGenericSchedule

/-! Pad a physical input by singleton axes. Its keys are precisely those
used by the padded atlas, and its tape executes the padded pieces. -/
namespace BSV2.RAM.GridRun.Input
open Polynomial AdjoinRoot SparseCount Tensor Tensor.Padding
noncomputable section
variable {p d : ℕ}

noncomputable def padGrid (x : Input p d)
    (ps : List (Piece x.I (AdjoinRoot x.Q))) : Input p d where
  n := x.n
  r := x.r
  G := SparseCount.padded x.G
  F := max x.axisMax 1
  ticks := ps.length
  h := x.h
  I := Axis x.I
  finite := fun _ => inferInstance
  decideEq := fun _ => inferInstance
  keys := BSV2.RAM.Gen.padKeys (A:=Unit) (m:=fun _ => x.G)
    (I:=fun _ => x.I) (fun _ => x.keys) ()
  Q := x.Q
  tape := Sync.pieceSchedule (ps.map (padPiece (G:=SparseCount.padded x.G)))
  support := Tensor.Padding.support x.support
  args := x.args

theorem padGrid_N (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q))) :
    (x.padGrid ps).N = x.N :=
  Tensor.Padding.volume (I:=x.I) (SparseCount.padded_cover x.G)

theorem padGrid_support_card (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q))) :
    (x.padGrid ps).support.card = x.support.card :=
  Tensor.Padding.support_card (I:=x.I) (SparseCount.padded_cover x.G) x.support

theorem padGrid_mem_support (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (z : Address ((x.padGrid ps).I)) :
    z ∈ (x.padGrid ps).support ↔
      lowerPoint (SparseCount.padded_cover x.G) z ∈ x.support :=
  Tensor.Padding.mem_support (SparseCount.padded_cover x.G) x.support z

theorem padGrid_arity (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (i : Fin (x.padGrid ps).G) :
    Fintype.card ((x.padGrid ps).I i) ≤ (x.padGrid ps).F := by
  change Fintype.card (Axis x.I i) ≤ max x.axisMax 1
  by_cases h : i.val < x.G
  · exact ((BSV2.RAM.Gen.axis_card_old i h).le.trans (axis_le_max x ⟨i.val,h⟩)).trans
      (le_max_left ..)
  · rw [BSV2.RAM.Gen.axis_card_new i h]
    exact le_max_right ..

theorem padGrid_stride (x : Input p d) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    [∀ i, Nonempty (x.I i)] : (x.padGrid ps).F ≤ (x.padGrid ps).N := by
  change max x.axisMax 1 ≤ (x.padGrid ps).N
  rw [padGrid_N]
  exact max_le (axisMax_le_N x) (show 0 < x.N from Fintype.card_pos)

end
end BSV2.RAM.GridRun.Input