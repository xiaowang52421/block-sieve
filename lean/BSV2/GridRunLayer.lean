import BSV2.GridRunOutcome
import BSV2.LunaSelectGridRound
import BSV2.LunaSelectGridLayers

/-! The computed branch exposes the two register values used by every sparse step and retains the verified numerical threshold. -/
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
variable {i : X → ℕ}

structure SparseLayer (Γ : Frame X) (u : X → WideJob p d b) (F : Kernel (p^(d+1)))
    (j : X → ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  sparse : ∀ y, sparseJ (u y) (j y)
  beta : Frozen Γ (fun y => betaJ (u y) (j y))
  count : Frozen Γ (fun y => moveCount (u y) (betaJ (u y) (j y)))
  bands : ∀ y, (SparseCount.divisor (2*clockAt (u y)) (ell (u y).val.n))^2 ≤ H (u y).val.n

namespace SparseLayer
variable (L : SparseLayer Γ u F j)

def scope (v : Live Γ Δ g) : SparseLayer Δ (fun y => u (g y)) F (fun y => j (g y)) :=
  ⟨L.live.trans v,fun _ => L.sparse _,L.beta.scope v,L.count.scope v,fun _ => L.bands _⟩

def atIndex [Fact (1<p^(d+1))] (hi : Frozen Γ i) (h : ∀ y, i y < (sectionProgram (u y)).length) :
    Round Γ u i (fun y => betaJ (u y) (j y)) :=
  makeRound L.live hi h L.beta (fun _ => betaJ_le _ _) L.count

include L in
theorem length : Frozen Γ (fun y => (sectionProgram (u y)).length) := by
  intro Y Δ f v
  exact ((Quick.const 2).mul (clock_frozen b (L.live.trans v))).congr
    fun _ => (sectionProgram_length _).symm

theorem alpha (_ : SparseLayer Γ u F j) (y : X) : F.alpha (u y).val.n ≤ 1 := F.upper

end SparseLayer

end WideJob
end

end BSV2.RAM.GridRun.Job
