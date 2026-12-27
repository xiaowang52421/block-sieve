import BSV2.LunaEdgesGridInvariant
import BSV2.LunaMovesGridFeedBuffer
import BSV2.GridRunTransition

/-! The forward loop keeps its input, accumulated exceptions, and surviving plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {j : X → ℕ} {C C' : ∀ y, Buffers (u y)} {D B A₀ : ∀ y, Plate (u y)} {R : X → ℕ}
def frontBank (z : WideJob p d b) (D B A : Plate z) : Buffers z :=
  putAt (putAt (seedBuffer z D) 1 B) 2 A

variable [hp : Fact p.Prime]
def forwardBank (z : WideJob p d b) (j : ℕ) (D : Plate z) (i : ℕ) : Buffers z :=
  frontBank z D (forwardPair z j D i).1 (forwardPair z j D i).2


omit hp in
theorem Transition.keep_bank (h : Transition Γ u false j C C' R)
    (init : ∀ y, C' y 0 = some (D y)) (sum : ∀ y, C' y 1 = some (B y))
    (tail : ∀ y, C' y 2 = some (A₀ y)) :
    Transition Γ u false j C (fun y => frontBank (u y) (D y) (B y) (A₀ y)) R := by
  refine h.weaken ?_
  intro y k _ E hE
  by_cases h₀ : k=0
  · subst k
    exact (init y).trans hE
  by_cases h₁ : k=1
  · subst k
    exact (sum y).trans hE
  by_cases h₂ : k=2
  · subst k
    exact (tail y).trans hE
  simp only [frontBank,seedBuffer,emptyAt,putAt,h₀,h₁,h₂,↓reduceIte,reduceCtorEq] at hE

omit hp in
theorem forwardBank_step (z : WideJob p d b) (j i : ℕ) (hi : i < (sectionProgram z).length)
    (D : Plate z) :
    forwardBank z j D (i+1) = frontBank z D
      ((forwardPair z j D i).1 + badAt z false j i hi (forwardPair z j D i).2)
      (normalAt z false j i hi (forwardPair z j D i).2) := by
  unfold forwardBank
  rw [forwardPair_succ z j i hi]

end
end BSV2.RAM.GridRun.Job.WideJob

