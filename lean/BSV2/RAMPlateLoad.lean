import BSV2.RAMPlateBuffer

/-! The padded load is paid by the same scale scan as its coded transform. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D A₀ : ∀ y, Plate (u y)}
  {Z : ∀ y, BundleInput (u y) (q y) (s y)}

theorem load_plate (F : Provider (p^(d+1))) (h : ℕ) (hs : Frozen Γ src)
    (hi : ∀ y, src y + extent (u y) ≤ loc y)
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) (stretch (s y) (q y) (D y)) w) := by
  refine within_pass (A:=2) ((Work.pad_rows (A:=fun y => flattenRows (code (u y)) (D y))
    hs H.tray (shape.lines.scope H.live) (H.dims.rows.mul H.req.groups).num
    (point_count (u:=u) H.live) (order_fast (u:=u) H.live) (width.scope H.live)
    (H.live.wide (bitSpace _)) (fun y => flatten_iff.mpr (input y))
    (fun y => (hi y).trans (tray_after ..))).post ?_) ?_
  · intro y w hw
    refine ⟨⟨_,hw.1⟩,(tray_rows _).mpr ?_⟩
    rw [stretch_layout]
    exact hw.2
  intro y
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (e y).columns_le)).trans
    (column_bill F (u y) (q y))

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
