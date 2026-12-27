import BSV2.GridRunStage
import BSV2.LunaRateGridPieceBound
import BSV2.GridRunTransition
import BSV2.LunaMovesGridBufferCopy
import BSV2.LunaMovesGridBufferAdd
import BSV2.LunaMovesGridBufferZero

/-! A fixed section allowance for the actual word operations on the eight buffers. -/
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
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}
variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}

variable [Fact p.Prime]

structure Meter (Γ : Frame X) (u : X → WideJob p d b) (F : Kernel (p^(d+1))) (c : ℕ)
    (j : X → ℕ) extends Stage Γ u F c j where
  bill : ∀ y, PieceBound F (u y) (j y)

namespace Meter
variable (M : Meter Γ u F c j)
def scope (t : Live Γ Δ g) : Meter Δ (fun y => u (g y)) F c (fun y => j (g y)) :=
  ⟨M.toStage.scope t,fun _ => M.bill _⟩

include M

theorem zero (hk : k < 8) :
    Transition Γ u rev j C (fun y => putAt (C y) k 0) (fun y => pieceFee F (u y) (j y)) :=
  (Transition.zero M.layer.live hk).mono fun y => (M.bill y).extent_le

theorem copy (ha : a < 8) (hk : k < 8) (ne : a ≠ k) (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C (fun y => putAt (C y) k (D y)) (fun y => pieceFee F (u y) (j y)) :=
  (Transition.copy M.layer.live ha hk ne hd).mono fun y => (M.bill y).extent_le

theorem add (ha : a < 8) (hk : k < 8) (ne : a ≠ k) (hd : ∀ y, C y a = some (D y))
    (hA : ∀ y, C y k = some (A₀ y)) :
    Transition Γ u rev j C (fun y => putAt (C y) k (A₀ y+D y)) (fun y => pieceFee F (u y) (j y)) :=
  (Transition.add M.layer.live ha hk ne hd hA).mono fun y => (M.bill y).extent_le

end Meter

end WideJob
end

end BSV2.RAM.GridRun.Job
