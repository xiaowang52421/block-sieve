import BSV2.RAMPlateLoad

/-! A packed prefix of the routed tray suffices for accumulation. This step costs a single pass over physical words. -/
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

theorem store_plate (F : Provider (p^(d+1))) (h : ℕ) (adj : Bool)
    (hf : ∀ y, FitsTray (u y) (q y) (s y))
    (hd : Frozen Γ dst) (ho : ∀ y, dst y + extent (u y) ≤ loc y)
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y))
    (r : ∀ y, Loaded (u y) (q y) (s y) (loc y)
      ((e y).routed adj (stretch (s y) (q y) (D y))) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + portion (u y) (q y) adj (targets (u y) (q y) (s y) (l y)) (D y))) := by
  refine within_pass (A:=2) (add_plate (u:=u)
    (D:=fun y => portion (u y) (q y) adj (targets (u y) (q y) (s y) (l y)) (D y))
    H.live H.tray hd ?_ old (fun y => .inr ((ho y).trans (tray_after ..)))) ?_
  · intro y
    rw [← (e y).contract (hf y)]
    exact shrink_layout (hf y) _ (r y)
  intro y
  exact (hf y).cost.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (e y).columns_le)).trans
    (column_bill F (u y) (q y)))

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
