import BSV2.GridRunMeter
import BSV2.GridRunNormal
import BSV2.LunaEdgesGridAt
import BSV2.LunaReachGridMaskFront

/-! Read the generated bitmap and charge the selected matrix action to the section. -/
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

variable [Fact p.Prime] [Fact (1<p^(d+1))]

theorem Stage.writeNormal (W : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (normalAt (u y) rev (j y) (i y) (he y) (D y)))
      (fun y => extent (u y) + allowanceAt F (u y) rev (j y) (i y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have W' := W.scope t
  have E := W'.edge ha hk ne (fun y => hd (f y)) H
  have B := ResidentRows.bitmap (fun y => (H y).1) W'.layer.live (hi.scope t)
    (fun y => (he (f y)).le.trans_eq (sectionProgram_length _)) hk
  exact W'.layer.writeNormal (rev:=rev) rev (hi.scope t) (fun y => he (f y)) E B

theorem Stage.addNormal (W : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y a = some (D y)) (hA : ∀ y, C y k = some (A₀ y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (A₀ y + normalAt (u y) rev (j y) (i y) (he y) (D y)))
      (fun y => allowanceAt F (u y) rev (j y) (i y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have W' := W.scope t
  have E := W'.edge ha hk ne (fun y => hd (f y)) H
  have B := ResidentRows.bitmap (fun y => (H y).1) W'.layer.live (hi.scope t)
    (fun y => (he (f y)).le.trans_eq (sectionProgram_length _)) hk
  exact W'.layer.addNormal (rev:=rev) rev (hi.scope t) (fun y => he (f y)) E B
    (fun y => (H y).2 k hk _ (hA (f y)))

theorem Meter.writeNormal (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (normalAt (u y) rev (j y) (i y) (he y) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.writeNormal rev ha hk ne hi he hd).mono fun y => (M.bill y).normal_le rev (i y) (he y)

theorem Meter.addNormal (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y a = some (D y)) (hA : ∀ y, C y k = some (A₀ y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (A₀ y + normalAt (u y) rev (j y) (i y) (he y) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.addNormal rev ha hk ne hi he hd hA).mono fun y =>
    (Nat.le_add_left ..).trans ((M.bill y).normal_le rev (i y) (he y))

omit [Fact p.Prime] in
theorem Meter.maskFront (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y ≤ 2 * clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate false (frontier (u y) rev (j y) (i y)) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.maskFront rev ha hk ne hi he hd).mono fun y => (M.bill y).extent_le

end WideJob
end

end BSV2.RAM.GridRun.Job
