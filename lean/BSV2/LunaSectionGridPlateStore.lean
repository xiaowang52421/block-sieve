import BSV2.LunaSectionGridPlateLoad

/-! Accumulate a routed tray in its original physical groups. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ y, AtScale (u y) (q y) (s y) (l y)} {c : ℕ}
variable {dst : X → ℕ} {D A₀ : ∀ y, Plate (u y)}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H

theorem store_plate (F : Kernel (p^(d+1))) (h : ℕ) (adj : Bool)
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
end
end BSV2.RAM.GridRun.Job.WideJob