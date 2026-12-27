import BSV2.LunaSectionGridPlateTransfer
import BSV2.RAMPadCombine

/-! Initialize and add physical plates without reading beyond the original layer. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

theorem zero_plate {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {dst : X → ℕ}
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (hd : Frozen Γ dst) :
    Work Γ (fun y => extent (u y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (0 : Plate (u y))) := by
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine (Work.zero_rows hd (((Job.shape b).lines.scope t).num) (point_count (u:=u) t).num
    (order_fast (u:=u) t).num ((Job.width b).scope t) (t.wide (Job.bitSpace b (p^(d+1))))).post ?_
  exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

theorem add_plate {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
    {src dst : X → ℕ} {D A₀ : ∀ y, Plate (u y)}
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Frozen Γ src) (hd : Frozen Γ dst)
    (ha₀ : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (hd₀ : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y))) :
    Work Γ (fun y => extent (u y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (A₀ y + D y)) := by
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine (Work.map_rows (A:=fun y => flattenRows (code (u y)) (D y))
    (B:=fun y => flattenRows (code (u y)) (A₀ y)) ha hd (((Job.shape b).lines.scope t).num)
    (point_count (u:=u) t).num (order_fast (u:=u) t).num ((Job.width b).scope t)
    (t.wide (Job.bitSpace b _)) (·+·) (fun y => flatten_iff.mpr (ha₀ y))
    (fun y => flatten_iff.mpr (hd₀ y)) sep).post ?_
  exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob