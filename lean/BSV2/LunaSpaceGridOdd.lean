import BSV2.GridRunCuts
import BSV2.GridRunLow
import BSV2.LunaEdgesGridHalf
import BSV2.LunaEdgesGridMaskBadRequest
import BSV2.GridRunAction

/-! At an odd section, the exceptional plate is projected through the remaining sections. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM.Gen BSV2.SparseCount
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j i : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)}

theorem Meter.oddForward (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length) (ho : ∀ y, i y % 2 = 1)
    (hd : ∀ y, C y 2 = some (D y)) :
    Transition Γ u false j C (fun y => putAt (low (C y)) 3
      (badAt (u y) false (j y) (i y) (he y) (D y))) (fun y => pieceFee F (u y) (j y)) := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have hr y := sectionIndex_half_lt (u y) (he y)
  have last : Frozen Γ (fun y => 2*clockAt (u y)) :=
    (Frozen.const 2).mul ((clock_frozen b).scope M.layer.live)
  let Z y := maskPlate true
    (SparseCount.abnormal (oddStep (u y) (i y/2) (hr y)).plan (betaJ (u y) (j y))) (D y)
  let P y := cutAt (u y) (j y) (i y) (i y+1) (i y/2) (hr y) false false (Z y)
  let Q y := cutAt (u y) (j y) (i y) (2*clockAt (u y)) (i y/2) (hr y) true true (D y)
  let C₁ y := putAt (C y) 4 (Z y)
  let C₂ y := putAt (C₁ y) 5 (P y)
  let C₃ y := putAt (C₂ y) 3 (Q y)
  have a := M.maskBad (C:=C) (D:=D) false
    (by decide : 2<8) (by decide : 4<8) (by decide) hi.sectionHalf hr hd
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

end
end BSV2.RAM.GridRun.Job.WideJob
