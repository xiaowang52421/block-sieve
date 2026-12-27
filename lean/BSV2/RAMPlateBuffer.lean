import BSV2.RAMPlateTransfer
import BSV2.RAMPadCombine

/-! Initialize and update the accumulated exceptional projection on the actual packed layer. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

variable {D A₀ : ∀ y, Plate (u y)}
  {Z : ∀ y, BundleInput (u y) (q y) (s y)}

theorem zero_plate (t : Live (frame p d b) Γ (fun y => (u y).val)) (hd : Frozen Γ dst) :
    Work Γ (fun y => extent (u y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (0 : Plate (u y))) := by
  refine (Work.zero_rows hd (shape.lines t) (point_count (u:=u) t).num
    (order_fast (u:=u) t).num (width.scope t) (t.wide (bitSpace (p^(d+1))))).post ?_
  exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

theorem add_plate (t : Live (frame p d b) Γ (fun y => (u y).val))
    (ha : Frozen Γ src) (hd : Frozen Γ dst)
    (ha₀ : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (hd₀ : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y))) :
    Work Γ (fun y => extent (u y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (A₀ y + D y)) := by
  refine (Work.map_rows (A:=fun y => flattenRows (code (u y)) (D y))
    (B:=fun y => flattenRows (code (u y)) (A₀ y)) ha hd (shape.lines t)
    (point_count (u:=u) t).num (order_fast (u:=u) t).num (width.scope t)
    (t.wide (bitSpace _)) (·+·) (fun y => flatten_iff.mpr (ha₀ y))
    (fun y => flatten_iff.mpr (hd₀ y)) sep).post ?_
  exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
