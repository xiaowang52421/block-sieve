import BSV2.GridRunStage
import BSV2.GridRunProgram
import BSV2.LunaRateGridBill
import BSV2.LunaSectionGridPlateTransfer

/-! The threshold is computed once in scratch above every plate. It selects a dense or sparse command while preserving the input and the support. -/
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

variable {F : Kernel (p^(d+1))} {c : ℕ} {A : ∀ i, Plate (u i)}
variable [Fact p.Prime] [Fact (1<p^(d+1))]

/-- A continuation for the long branch. The bound and the memory needed by the
test itself are charged outside this continuation. -/
def LongBranch (Γ : Frame X) (u : X → WideJob p d b) (F : Kernel (p^(d+1))) (c : ℕ)
    (rev : Bool) (A : ∀ i, Plate (u i)) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    Stage Δ (fun y => u (f y)) F c (fun _ => 0) →
    (∀ y, (u (f y)).val.Mask rev 0 0 (Δ.mem y)) →
    (∀ y, Groups (code (u (f y))) (Δ.mem y) (slotAt (u (f y)) 0) (A (f y))) →
    Work Δ (fun y => lapFee F (u (f y)) 0)
      (fun y w => Outcome (u (f y)) rev (A (f y)) w)

theorem choose_result (t : Live (frame p d b) Γ (fun y => (u y).val)) (rev : Bool)
    (qc : ∀ y, Ready F c (u y))
    (hm : ∀ y, (u y).val.Mask rev 0 0 (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (slotAt (u y) 0) (A y))
    (sparse : LongBranch Γ u F c rev A) :
    Work Γ (fun y => layerBill F (u y) 0) (fun y w => Outcome (u y) rev (A y) w) := by
  classical
  let R y := if sparseJ (u y) 0 then lapFee F (u y) 0 else fullCost F 4 (u y)
  refine choose_layers (u:=u) (R:=R) (j:=fun _ => 0)
    (loc:=fun y => tempAt (u y)) 4 t (.const 0) (fun _ => by omega) (tempAt_frozen t) ?_ ?_
  · intro Y Δ f v ha hs hb hc
    have stage : Stage Δ (fun y => u (f y)) F c (fun _ => 0) :=
      ⟨⟨t.trans v,hs,hb,hc,fun y => (qc _).bands⟩,fun _ => (qc _).space,
        fun y => (qc _).cap.raise (by omega)⟩
    refine (sparse v stage ?_ (fun y => hold (hd _) (ha y) (slot_below_temp _ 0 (by decide)))).mono ?_
    · intro y i
      have h : points (u (f y)) ≤ tempAt (u (f y)) :=
        ((above _).trans (Nat.le_succ _)).trans
          ((baseAt_le_slotAt _ 8).trans (flagsAt_le_tempAt _))
      rw [(ha y).read (show 0+i.val < tempAt (u (f y)) from by
        rw [zero_add];exact i.isLt.trans_le h)]
      exact hm _ i
    intro y
    simp only [R,hs y,↓reduceIte,le_refl]
  · intro Y Δ f v ha hs
    refine (dense_result (u:=fun y => u (f y)) (A:=fun y => A (f y))
      (t.trans v) rev (fun _ => qc _)
      (fun y => hold (hd _) (ha y) (slot_below_temp _ 0 (by decide)))).mono ?_
    intro y
    simp only [R,hs y,↓reduceIte,le_refl]

end WideJob
end

end BSV2.RAM.GridRun.Job
