import BSV2.RAMBuffersMeter
import BSV2.LunaReachNormalAdd
import BSV2.LunaReachMaskFront
import BSV2.LunaSelectMaskBad

/-! Charge each fixed buffer operation to the common piece allowance. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {j i ref : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D A₀ : ∀ y, Plate (u y)} {a k : ℕ}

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

omit [Fact (1<p^(d+1))] in
theorem Meter.maskFront (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y ≤ 2 * clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate false (frontier (u y) rev (j y) (i y)) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.maskFront rev ha hk ne hi he hd).mono fun y => (M.bill y).extent_le

theorem Meter.maskBad (M : Meter Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hr : Frozen Γ ref) (ht : ∀ y, ref y < clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate true
        (SparseCount.abnormal (oddStep (u y) (ref y) (ht y)).plan (betaJ (u y) (j y))) (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.maskBad rev ha hk ne hr ht hd).mono fun y => (M.bill y).mask_le

end
end BSV2.RAM.Main.Job.WideJob

