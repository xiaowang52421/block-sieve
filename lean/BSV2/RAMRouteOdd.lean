import BSV2.RAMBuffersCuts
import BSV2.RAMBuffersLow
import BSV2.LunaSelectMaskBadRequest
import BSV2.LunaReachMeter
import BSV2.LunaSectionTransitionCycle

/-! At an odd forward step, apply the direct tail and the correction through the restricted one-step transform. All projections are real traversals of the stored planes. -/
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
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}
variable [Fact (1<p^(d+1))]

theorem Meter.oddForward (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) (ho : ∀ y, i y % 2 = 1)
    (hd : ∀ y, C y 2 = some (D y)) :
    Transition Γ u false j C (fun y => putAt (low (C y)) 3
      (badAt (u y) false (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  have hr y := sectionIndex_half_lt (u y) (he y)
  have last : Frozen Γ (fun y => 2*clockAt (u y)) :=
    (Frozen.const 2).mul (clock_frozen.scope M.layer.live)
  let Z y := maskPlate true
    (SparseCount.abnormal (oddStep (u y) (i y/2) (hr y)).plan (betaJ (u y) (j y))) (D y)
  let P y := cutAt (u y) (j y) (i y) (i y+1) (i y/2) (hr y) false false (Z y)
  let Q y := cutAt (u y) (j y) (i y) (2*clockAt (u y)) (i y/2) (hr y) true true (D y)
  let C₁ y := putAt (C y) 4 (Z y)
  let C₂ y := putAt (C₁ y) 5 (P y)
  let C₃ y := putAt (C₂ y) 3 (Q y)
  have a := M.maskBad false (by decide : 2<8) (by decide : 4<8) (by decide) hi.sectionHalf hr hd
  have b := M.project (rev:=false) (C:=C₁) (D:=Z)
    false false (by decide : 4<8) (by decide : 5<8) (by decide)
    hi (hi.add (.const 1)) hi.sectionHalf hr (fun _ => rfl)
  have e := M.project (rev:=false) (C:=C₂) (D:=D)
    true true (by decide : 2<8) (by decide : 3<8) (by decide)
    hi last hi.sectionHalf hr (fun y => hd y)
  have f := M.accumulate (rev:=false) (C:=C₃) (D:=P) (A₀:=Q)
    true true (by decide : 5<8) (by decide : 3<8) (by decide)
    (hi.add (.const 1)) last hi.sectionHalf hr (fun _ => rfl) (fun _ => rfl)
  refine (((a.chain b).chain e).chain f).keep_low ?_ ?_
  · intro y k hk
    simp only [C₃,C₂,C₁,putAt,show k ≠ 3 by omega,show k ≠ 4 by omega,show k ≠ 5 by omega,↓reduceIte]
  · intro y
    exact congrArg some (project_badAt_forward (u y) (j y) (i y) (he y) (ho y) (hr y) (D y)).symm

end WideJob
end

end BSV2.RAM.Main.Job
