import BSV2.RAMBuffersCuts
import BSV2.RAMBuffersLow
import BSV2.LunaReachMeter
import BSV2.LunaSelectMaskBadRequest
import BSV2.LunaSectionTransitionCycle

/-! Execute the three projections of an odd reverse step and retain the low buffers. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {j i : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)}

theorem Meter.oddReverse (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) (ho : ∀ y, i y%2=1)
    (hd : ∀ y, C y 0 = some (D y)) :
    Transition Γ u true j C
      (fun y => putAt (low (C y)) 3 (badAt (u y) true (j y) (i y) (he y) (D y)))
      (fun y => pieceFee F (u y) (j y)) := by
  let r : X → ℕ := fun y => i y/2
  let e : X → ℕ := fun y => 2*clockAt (u y)
  have hr : Frozen Γ r := hi.sectionHalf
  have ht : ∀ y, r y < clockAt (u y) := fun y => sectionIndex_half_lt (u y) (he y)
  have hend : Frozen Γ e := (Frozen.const 2).mul (clock_frozen.scope M.layer.live)
  have hnext : Frozen Γ (fun y => i y+1) := hi.add (.const 1)
  let A₂ : ∀ y, Plate (u y) := fun y =>
    cutAt (u y) (j y) (i y+1) (e y) (r y) (ht y) true false (D y)
  let A₁ : ∀ y, Plate (u y) := fun y =>
    cutAt (u y) (j y) (i y) (i y+1) (r y) (ht y) false true (A₂ y)
  let B : ∀ y, Plate (u y) := fun y => maskPlate true
    (SparseCount.abnormal (oddStep (u y) (r y) (ht y)).plan (betaJ (u y) (j y))) (A₁ y)
  let C₁ : ∀ y, Buffers (u y) := fun y => putAt (C y) 4 (A₂ y)
  let C₂ : ∀ y, Buffers (u y) := fun y => putAt (C₁ y) 5 (A₁ y)
  let C₃ : ∀ y, Buffers (u y) := fun y => putAt (C₂ y) 3 (B y)
  let C₄ : ∀ y, Buffers (u y) := fun y => putAt (C₃ y) 3
    (B y + cutAt (u y) (j y) (i y) (e y) (r y) (ht y) true false (D y))
  have t₂ : Transition Γ u true j C C₁ (fun y => pieceFee F (u y) (j y)) :=
    M.project (rev:=true) (a:=0) (k:=4) true false (by decide) (by decide) (by decide)
      hnext hend hr ht hd
  have hd₁ : ∀ y, C₁ y 4 = some (A₂ y) := fun y => by simp [C₁,putAt]
  have t₁ : Transition Γ u true j C₁ C₂ (fun y => pieceFee F (u y) (j y)) :=
    M.project (rev:=true) (a:=4) (k:=5) false true (by decide) (by decide) (by decide)
      hi hnext hr ht hd₁
  have hd₂ : ∀ y, C₂ y 5 = some (A₁ y) := fun y => by simp [C₂,putAt]
  have t₃ : Transition Γ u true j C₂ C₃ (fun y => pieceFee F (u y) (j y)) :=
    M.maskBad true (a:=5) (k:=3) (by decide) (by decide) (by decide) hr ht hd₂
  have hd₃ : ∀ y, C₃ y 0 = some (D y) := fun y => by simp [C₃,C₂,C₁,putAt,hd y]
  have hb₃ : ∀ y, C₃ y 3 = some (B y) := fun y => by simp [C₃,putAt]
  have t₀ : Transition Γ u true j C₃ C₄ (fun y => pieceFee F (u y) (j y)) :=
    M.accumulate (rev:=true) (a:=0) (k:=3) true false (by decide) (by decide) (by decide)
      hi hend hr ht hd₃ hb₃
  have all := ((t₂.chain t₁).chain t₃).chain t₀
  refine all.keep_low ?_ ?_
  · intro y k hk
    have h₃ : k ≠ 3 := by omega
    have h₄ : k ≠ 4 := by omega
    have h₅ : k ≠ 5 := by omega
    simp only [C₄,C₃,C₂,C₁,putAt,h₃,h₄,h₅,↓reduceIte]
  · intro y
    simp only [C₄,putAt,↓reduceIte,Option.some.injEq]
    exact (project_badAt_reverse (u y) (j y) (i y) (he y) (ho y) (ht y) (D y)).symm

end
end BSV2.RAM.Main.Job.WideJob
