import BSV2.GridRunPassState
import BSV2.LunaSectionGridPlateBuffer

/-! Load the padded tray using the scan allowance. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)} {c : ℕ}
variable {src : X → ℕ} {D : ∀ y, Plate (u y)}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H

theorem load_plate (F : Kernel (p^(d+1))) (h : ℕ) (hs : Frozen Γ src)
    (hi : ∀ y, src y + extent (u y) ≤ loc y)
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) (stretch (s y) (q y) (D y)) w) := by
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine within_pass (A:=2) ((Work.pad_rows (A:=fun y => flattenRows (code (u y)) (D y))
    hs H.tray ((Job.shape b).lines.scope H.live) (H.dims.rows.mul H.req.groups).num
    (point_count (u:=u) H.live) (order_fast (u:=u) H.live) ((Job.width b).scope H.live)
    (H.live.wide (Job.bitSpace b _)) (fun y => flatten_iff.mpr (input y))
    (fun y => (hi y).trans (tray_after ..))).post ?_) ?_
  · intro y w hw
    refine ⟨⟨_,hw.1⟩,(tray_rows _).mpr ?_⟩
    rw [stretch_layout]
    exact hw.2
  intro y
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (e y).columns_le)).trans
    (column_bill F (u y) (q y))

end Pass
end
end BSV2.RAM.GridRun.Job.WideJob