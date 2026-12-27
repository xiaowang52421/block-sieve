import BSV2.LunaSelectBackCore
import BSV2.RAMRouteBranch
import BSV2.LunaSectionTransitionCycle

/-! Traverse the reverse section using the actual parity-dependent transitions. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {j i : X → ℕ}

theorem Meter.reverseStep (M : Meter Γ u F c j) (D : ∀ y, Plate (u y))
    (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length) :
    Transition Γ u true j
      (fun y => backBuffer (u y) (j y) (D y) (i y+1))
      (fun y => backBuffer (u y) (j y) (D y) (i y))
      (fun y => pieceFee F (u y) (j y)) := by
  let C y := backBuffer (u y) (j y) (D y) (i y+1)
  let E y := putAt (low (C y)) 3 (badAt (u y) true (j y) (i y) (he y) (D y))
  have h₀ y : C y 0 = some (D y) := by simp [C,backBuffer,seedBuffer,putAt]
  have t₁ : Transition Γ u true j C E (fun y => pieceFee F (u y) (j y)) :=
    M.reverseBad hi he h₀
  have e₀ y : E y 0 = some (D y) := by simp [E,low,putAt,h₀ y]
  have e₂ y : E y 2 = some (backAt (u y) (j y) (i y+1) (D y)) := by
    simp [E,low,C,backBuffer,putAt]
  have e₃ y : E y 3 = some (badAt (u y) true (j y) (i y) (he y) (D y)) := by
    simp [E,putAt]
  exact t₁.chain (M.reverseCore hi he e₀ e₂ e₃)

theorem Meter.reverseLoop (M : Meter Γ u F c j) (D : ∀ y, Plate (u y)) :
    Transition Γ u true j
      (fun y => backBuffer (u y) (j y) (D y) (2*clockAt (u y)))
      (fun y => backBuffer (u y) (j y) (D y) 0)
      (fun y => 2*clockAt (u y)*(pieceFee F (u y) (j y)+1)) := by
  refine Transition.cycleDown (I:=fun y i => backBuffer (u y) (j y) (D y) i)
    (R:=fun y => pieceFee F (u y) (j y)) M.layer.live ?_
  intro Y Δ f t i hi he
  exact (M.scope t).reverseStep (fun y => D (f y)) hi he

end
end BSV2.RAM.Main.Job.WideJob
