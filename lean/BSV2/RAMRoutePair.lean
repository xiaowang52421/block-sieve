import BSV2.RAMBuffersLow
import BSV2.LunaMovesFeedBuffer
import BSV2.LunaScaleForwardPair
import BSV2.LunaSpaceTransitionRules

/-! The forward loop keeps a fixed input, an accumulated exceptional sum, and the surviving normal vector. -/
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

def frontBank (z : WideJob p d b) (D B A : Plate z) : Buffers z :=
  putAt (putAt (seedBuffer z D) 1 B) 2 A

def forwardBank (z : WideJob p d b) (j : ℕ) (D : Plate z) (i : ℕ) : Buffers z :=
  frontBank z D (forwardPair z j D i).1 (forwardPair z j D i).2

omit [Fact (1<p^(d+1))] in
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

theorem forwardBank_step (z : WideJob p d b) (j i : ℕ) (hi : i < (sectionProgram z).length)
    (D : Plate z) :
    forwardBank z j D (i+1) = frontBank z D
      ((forwardPair z j D i).1 + badAt z false j i hi (forwardPair z j D i).2)
      (normalAt z false j i hi (forwardPair z j D i).2) := by
  unfold forwardBank
  rw [forwardPair_succ z j i hi]

end WideJob
end

end BSV2.RAM.Main.Job
