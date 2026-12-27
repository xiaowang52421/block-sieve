import BSV2.GridRunBufferStep
import BSV2.LunaSelectGridMaskBad
import BSV2.LunaSelectGridSection

/-! The complementary mask is computed from its section number within the common allowance. -/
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

variable [Fact (1<p^(d+1))] {ref : X → ℕ}

theorem Meter.maskBad (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hr : Frozen Γ ref) (ht : ∀ y, ref y < clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate true
        (SparseCount.abnormal (oddStep (u y) (ref y) (ht y)).plan (betaJ (u y) (j y))) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.maskBad rev ha hk ne hr ht hd).mono fun y => (M.bill y).mask_le

end WideJob
end

end BSV2.RAM.GridRun.Job
