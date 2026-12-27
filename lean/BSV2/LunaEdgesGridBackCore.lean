import BSV2.GridRunBufferStep
import BSV2.LunaEdgesGridInvariant
import BSV2.LunaMovesGridFeedBuffer

/-! The ordinary reverse step combines the masked exception and normal plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]

def backBuffer (z : WideJob p d b) (j : ℕ) (D : Plate z) (i : ℕ) : Buffers z :=
  putAt (seedBuffer z D) 2 (backAt z j i D)

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {c : ℕ} {j i : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)}

theorem Meter.reverseCore (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y 0 = some (D y))
    (hn : ∀ y, C y 2 = some (backAt (u y) (j y) (i y+1) (D y)))
    (hb : ∀ y, C y 3 = some (badAt (u y) true (j y) (i y) (he y) (D y))) :
    Transition Γ u true j C (fun y => backBuffer (u y) (j y) (D y) (i y))
      (fun y => pieceFee F (u y) (j y)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  have hbound y : i y ≤ 2*clockAt (u y) := by
    have h := he y
    rw [sectionProgram_length] at h
    omega
  let A y := maskPlate false (frontier (u y) true (j y) (i y))
    (badAt (u y) true (j y) (i y) (he y) (D y))
  let N y := normalAt (u y) true (j y) (i y) (he y)
    (backAt (u y) (j y) (i y+1) (D y))
  let C₁ y := putAt (C y) 1 (A y)
  let C₂ y := putAt (C₁ y) 1 (A y + N y)
  let C₃ y := putAt (C₂ y) 2 (A y + N y)
  have t₁ : Transition Γ u true j C C₁ (fun y => pieceFee F (u y) (j y)) :=
    M.maskFront true (by decide : 3<8) (by decide : 1<8) (by decide) hi hbound hb
  have t₂ : Transition Γ u true j C₁ C₂ (fun y => pieceFee F (u y) (j y)) :=
    M.addNormal true (by decide : 2<8) (by decide : 1<8) (by decide) hi he
      (fun y => by simpa [C₁,putAt] using hn y) (fun _ => rfl)
  have t₃ : Transition Γ u true j C₂ C₃ (fun y => pieceFee F (u y) (j y)) :=
    M.copy (by decide : 1<8) (by decide : 2<8) (by decide) (fun _ => rfl)
  have hstep y : A y + N y = backAt (u y) (j y) (i y) (D y) :=
    (backAt_step (u y) (j y) (i y) (he y) (D y)).symm
  refine ((t₁.chain t₂).chain t₃).weaken ?_
  intro y k _ V hV
  by_cases h₂ : k = 2
  · subst k
    have h : V = backAt (u y) (j y) (i y) (D y) := by
      simpa [backBuffer,putAt] using hV.symm
    subst V
    simp only [C₃,putAt,↓reduceIte,Option.some.injEq]
    exact hstep y
  by_cases h₀ : k = 0
  · subst k
    have h : V = D y := by simpa [backBuffer,seedBuffer,putAt] using hV.symm
    subst V
    simpa [C₃,C₂,C₁,putAt] using hd y
  · simp [backBuffer,seedBuffer,putAt,emptyAt,h₂,h₀] at hV

end
end BSV2.RAM.GridRun.Job.WideJob


