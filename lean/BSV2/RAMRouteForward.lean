import BSV2.RAMRouteBranch
import BSV2.RAMRouteUpdate

/-! The surviving normal vector and the sum already assigned to their first exception advance together over the full program. -/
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

theorem forwardStep (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (D : ∀ y, Plate (u y)) :
    Transition Γ u false j (fun y => forwardBank (u y) (j y) (D y) (i y))
      (fun y => forwardBank (u y) (j y) (D y) (i y+1)) (fun y => pieceFee F (u y) (j y)) := by
  let V y := forwardPair (u y) (j y) (D y) (i y)
  have step := M.forwardBad (C:=fun y => forwardBank (u y) (j y) (D y) (i y))
    (D:=fun y => (V y).2) hi he (fun _ => rfl)
  have upd := M.updateForward hi he D (fun y => (V y).1) (fun y => (V y).2)
    (fun y => badAt (u y) false (j y) (i y) (he y) (V y).2)
  exact (step.chain upd).congr fun y => (forwardBank_step (u y) (j y) (i y) (he y) (D y)).symm

theorem forwardLoop (D : ∀ y, Plate (u y)) :
    Transition Γ u false j (fun y => forwardBank (u y) (j y) (D y) 0)
      (fun y => forwardBank (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => 2*clockAt (u y)*(pieceFee F (u y) (j y)+1)) := by
  refine Transition.cycle (I:=fun y => forwardBank (u y) (j y) (D y))
    (R:=fun y => pieceFee F (u y) (j y)) M.layer.live ?_
  intro Y Δ f t h hh he
  exact (M.scope t).forwardStep hh he (fun y => D (f y))

end Meter

end WideJob
end

end BSV2.RAM.Main.Job
