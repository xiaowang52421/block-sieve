import BSV2.RAMRouteForward
import BSV2.LunaScaleEnds
import BSV2.LunaSelectBackLoop
import BSV2.LunaMovesLayer

/-! Initialize and collect the two sweeps. In the reverse sweep the last frontier selects the initial vector. The first frontier already projects the result for the store. -/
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
namespace Meter
variable (M : Meter Γ u F c j)
include M

theorem forward (A : ∀ y, (u y).val.StripeRow) :
    Transition Γ u false j (fun y => seedBuffer (u y) (input (u y) false (j y) (A y)))
      (fun y => putAt (emptyAt (u y)) 1 (discharged (u y) false (j y) (A y)))
      (fun y => lapFee F (u y) (j y)) := by
  let D y := input (u y) false (j y) (A y)
  have p y : pieceFee F (u y) (j y) ≤ lapFee F (u y) (j y) := Nat.le_add_left ..
  have k y : 2*clockAt (u y)*(pieceFee F (u y) (j y)+1) ≤ lapFee F (u y) (j y) :=
    Nat.le_add_right ..
  exact (((M.startForward D).mono p).chain ((M.forwardLoop D).mono k)).chain
    ((M.endForward A).mono p)

theorem startReverse (D : ∀ y, Plate (u y)) :
    Transition Γ u true j (fun y => seedBuffer (u y) (D y))
      (fun y => backBuffer (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => pieceFee F (u y) (j y)) := by
  have last : Frozen Γ (fun y => 2*clockAt (u y)) :=
    (Frozen.const 2).mul (clock_frozen.scope M.layer.live)
  have s := M.maskFront (C:=fun y => seedBuffer (u y) (D y)) (D:=D) true
    (by decide : 0<8) (by decide : 2<8) (by decide) last (fun _ => le_rfl) (fun _ => rfl)
  refine s.congr ?_
  intro y
  rw [backBuffer,backAt_end]

theorem reverse (A : ∀ y, (u y).val.StripeRow) :
    Transition Γ u true j (fun y => seedBuffer (u y) (input (u y) true (j y) (A y)))
      (fun y => putAt (emptyAt (u y)) 2 (discharged (u y) true (j y) (A y)))
      (fun y => lapFee F (u y) (j y)) := by
  let D y := input (u y) true (j y) (A y)
  have p y : pieceFee F (u y) (j y) ≤ lapFee F (u y) (j y) := Nat.le_add_left ..
  have k y : 2*clockAt (u y)*(pieceFee F (u y) (j y)+1) ≤ lapFee F (u y) (j y) :=
    Nat.le_add_right ..
  refine (((M.startReverse D).mono p).chain ((M.reverseLoop D).mono k)).weaken ?_
  intro y t _ E hE
  by_cases ht : t = 2
  · subst t
    exact (congrArg some (backAt_input_mask (u y) (j y) (A y))).trans hE
  simp only [putAt,emptyAt,ht,↓reduceIte,reduceCtorEq] at hE

end Meter

end WideJob
end

end BSV2.RAM.Main.Job
