import BSV2.GridRunMeter
import BSV2.LunaMovesGridEnter
import BSV2.GridRunOutcome

/-! Charge initialization and test the output against the actual contents of the final slot. -/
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

def expected (z : WideJob p d b) (rev : Bool) (D : Plate z) : Plate z :=
  if rev then maskPlate false z.val.P.support (fullImage z true D) else fullImage z false D

def finalBuffer (z : WideJob p d b) (rev : Bool) (D : Plate z) : Buffers z :=
  putAt (emptyAt z) (resultSlot rev) (expected z rev D)

omit [Fact p.Prime] in
theorem read_final {z : WideJob p d b} {rev : Bool} {D : Plate z} {j : ℕ} {m : Mem}
    (h : Stores z rev j (finalBuffer z rev D) m) : Outcome z rev D m := by
  cases rev
  · exact Outcome.full (h.2 1 (by decide) _ rfl)
  · exact Outcome.transpose (h.2 2 (by decide) _ rfl)

theorem Meter.runFrom (M : Meter Γ u F c j)
    (hm : ∀ y, (u y).val.Mask rev (j y) 0 (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (slotAt (u y) 0) (D y))
    (step : Transition Γ u rev j (fun y => seedBuffer (u y) (D y))
      (fun y => finalBuffer (u y) rev (D y)) (fun y => lapFee F (u y) (j y))) :
    Work Γ (fun y => lapFee F (u y) (j y)) (fun y w => Outcome (u y) rev (D y) w) := by
  refine ((enter_buffer M.layer hm hd).mono (fun y => (M.bill y).entry_le rev)).chain ?_
  intro Y Δ f t H
  exact (step t H).post fun _ _ hw => read_final hw.2

end WideJob
end

end BSV2.RAM.GridRun.Job
