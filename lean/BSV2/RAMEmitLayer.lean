import BSV2.RAMEmitRun
import BSV2.RAMEmitReach
import BSV2.RAMEmitBound
import BSV2.LunaScaleBranch

/-! The runtime branch supplies the sparse width and code count once. Every round reuses the corresponding register values. -/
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

variable {j i : X → ℕ} {rev : Bool} {addr : X → ℕ}

structure SparseLayer (Γ : Frame X) (u : X → WideJob p d b) (F : Provider (p^(d+1)))
    (j : X → ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  alpha : ∀ y, F.alpha (u y).val.n ≤ 1
  sparse : ∀ y, sparseJ (u y) (j y)
  beta : Frozen Γ (fun y => betaJ (u y) (j y))
  count : Frozen Γ (fun y => moveCount (u y) (betaJ (u y) (j y)))

namespace SparseLayer
variable (L : SparseLayer Γ u F j)

def scope (v : Live Γ Δ g) : SparseLayer Δ (fun y => u (g y)) F (fun y => j (g y)) :=
  ⟨L.live.trans v,fun _ => L.alpha _,fun _ => L.sparse _,L.beta.scope v,L.count.scope v⟩

variable [Fact (1<p^(d+1))]

def atIndex (hi : Frozen Γ i) (h : ∀ y, i y < (sectionProgram (u y)).length) :
    Round Γ u i (fun y => betaJ (u y) (j y)) :=
  makeRound L.live hi h L.beta (fun _ => betaJ_le _ _) L.count

include L in
theorem length : Frozen Γ (fun y => (sectionProgram (u y)).length) := by
  intro Y Δ f v
  exact ((Quick.const 2).mul (clock_frozen (L.live.trans v))).congr
    fun _ => (sectionProgram_length _).symm

end SparseLayer

end WideJob
end

end BSV2.RAM.Main.Job
