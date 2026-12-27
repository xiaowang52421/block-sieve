import BSV2.GridRunRunFrom
import BSV2.LunaSpaceGridForward
import BSV2.LunaScaleGridEnds
import BSV2.LunaEdgesGridBackLoop
import BSV2.LunaEdgesGridInvariant

/-! The two directions of a maximal sparse run have distinct outputs. Only forward calls require input support. -/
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
namespace Meter
variable (M : Meter Γ u F c j)
include M

theorem forward (D : ∀ y, Plate (u y)) (hD : ∀ y, inputReady (u y) false (D y)) :
    Transition Γ u false j (fun y => seedBuffer (u y) (D y))
      (fun y => finalBuffer (u y) false (D y))
      (fun y => lapFee F (u y) (j y)) := by
  have p y : pieceFee F (u y) (j y) ≤ lapFee F (u y) (j y) := Nat.le_add_left ..
  have k y : 2*clockAt (u y)*(pieceFee F (u y) (j y)+1) ≤ lapFee F (u y) (j y) :=
    Nat.le_add_right ..
  exact (((M.startForward D).mono p).chain ((M.forwardLoop D).mono k)).chain
    ((M.endForward D hD).mono p)

theorem startReverse (D : ∀ y, Plate (u y)) :
    Transition Γ u true j (fun y => seedBuffer (u y) (D y))
      (fun y => backBuffer (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => pieceFee F (u y) (j y)) := by
  let : Fact (1<p^(d+1)) := ⟨Job.two p d⟩
  have last : Frozen Γ (fun y => 2*clockAt (u y)) :=
    (Frozen.const 2).mul ((clock_frozen b).scope M.layer.live)
  have s := M.maskFront (C:=fun y => seedBuffer (u y) (D y)) (D:=D) true
    (by decide : 0<8) (by decide : 2<8) (by decide) last (fun _ => le_rfl) (fun _ => rfl)
  refine s.congr ?_
  intro y
  rw [backBuffer,backAt_end]

theorem reverse (D : ∀ y, Plate (u y)) :
    Transition Γ u true j (fun y => seedBuffer (u y) (D y))
      (fun y => finalBuffer (u y) true (D y)) (fun y => lapFee F (u y) (j y)) := by
  have p y : pieceFee F (u y) (j y) ≤ lapFee F (u y) (j y) := Nat.le_add_left ..
  have k y : 2*clockAt (u y)*(pieceFee F (u y) (j y)+1) ≤ lapFee F (u y) (j y) :=
    Nat.le_add_right ..
  refine (((M.startReverse D).mono p).chain ((M.reverseLoop D).mono k)).weaken ?_
  intro y t _ E hE
  by_cases ht : t = 2
  · subst t
    exact (congrArg some (backAt_zero (u y) (j y) (D y))).trans hE
  simp only [finalBuffer,resultSlot,putAt,emptyAt,ht,↓reduceIte,reduceCtorEq] at hE

end Meter

end WideJob
end

end BSV2.RAM.GridRun.Job
