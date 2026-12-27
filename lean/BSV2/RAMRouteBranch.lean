import BSV2.RAMRouteOdd
import BSV2.LunaSelectReverse
import BSV2.LunaEdgesEven
import BSV2.LunaSectionTransitionParity

/-! The parity test is executed in the machine. Monomial steps write zero and odd steps perform the three projections. -/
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

theorem evenBad (rev : Bool) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (ho : ∀ y, i y % 2 = 0) (D : ∀ y, Plate (u y)) :
    Transition Γ u rev j C (fun y => putAt (low (C y)) 3
      (badAt (u y) rev (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine (M.zero (C:=C) (rev:=rev) (by decide : 3<8)).keep_low ?_ ?_
  · exact fun _ _ hk => putAt_hi hk le_rfl _ _
  · intro y
    rw [badAt_even_mod (u y) rev (j y) (i y) (he y) (ho y)]
    rfl

theorem forwardBad (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y 2 = some (D y)) :
    Transition Γ u false j C (fun y => putAt (low (C y)) 3
      (badAt (u y) false (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine Transition.parity hi ?_ ?_
  · intro Y Δ f t ho
    exact (M.scope t).evenBad false (fun y => he (f y)) ho (fun y => D (f y))
  · intro Y Δ f t ho
    exact (M.scope t).oddForward (hi.scope t) (fun y => he (f y)) ho (fun y => hd (f y))

theorem reverseBad (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y 0 = some (D y)) :
    Transition Γ u true j C (fun y => putAt (low (C y)) 3
      (badAt (u y) true (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  refine Transition.parity hi ?_ ?_
  · intro Y Δ f t ho
    exact (M.scope t).evenBad true (fun y => he (f y)) ho (fun y => D (f y))
  · intro Y Δ f t ho
    exact (M.scope t).oddReverse (hi.scope t) (fun y => he (f y)) ho (fun y => hd (f y))

end Meter

end WideJob
end

end BSV2.RAM.Main.Job
