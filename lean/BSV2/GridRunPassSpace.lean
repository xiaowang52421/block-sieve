import BSV2.GridRunRouted
import BSV2.LunaSpaceGridPass
import BSV2.GridRunPrior

/-! Shared bounds for every coefficient row, encoded stack, and adjoint call. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

theorem FitsPass.tray (h : FitsPass c z v β a) :
    countAt z<trayAt z v β a := h.start.trans (tray_after _ _ _ _)

theorem FitsPass.block_room (h : FitsPass c z v β a) :
    trayAt z v β a + blockCount z v β*volume z v ≤ v.origin := by
  rw [← cells_mul]
  exact (Nat.le_add_right ..).trans h.space

theorem FitsPass.scan_room (h : FitsPass c z v β a) :
    stackAt z v β a + columns z v*volume z v ≤ v.origin := by
  rw [← cells_mul]
  exact h.space

theorem FitsPass.scans (h : FitsPass c z v β a) (e : AtScale z v β i) (b' : Bool) :
    Span c z {v.expand (aux z v) with adj:=b'} (stackAt z v β a) := by
  refine ⟨h.tray.trans_le (stack_after ..),?_,h.cap,h.tick,h.limit,e.width_pos⟩
  have q := h.space
  rw [past,expanded_cells] at q
  exact q

end WideJob
end

end BSV2.RAM.GridRun.Job
