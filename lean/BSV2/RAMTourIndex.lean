import BSV2.RAMTourState

/-! The accumulator at a loop boundary contains the incoming value plus exactly the accepted earlier contributions. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

def running (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) (i : ℕ) := A + ∑ j ∈ range i, stepValue z v β adj D j

theorem running_zero (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) : running z v β adj D A 0 = A := by
  rw [running,range_zero,sum_empty,add_zero]

theorem running_succ (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) (i : ℕ) :
    running z v β adj D A (i+1) = running z v β adj D A i + stepValue z v β adj D i := by
  rw [running,running,sum_range_succ,add_assoc]

theorem running_last (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (D A : Plate z) : running z v β adj D A (ell z.val.n+1) = A + tourValue z v β adj D := by
  rw [running,tour_value]

def AtIndex (z : WideJob p d b) (v : Request) (β : ℕ) (adj : Bool)
    (x y a : ℕ) (D A : Plate z) (m : Mem) (i : ℕ) :=
  Ongoing z x y a D (running z v β adj D A i) m

end WideJob
end

end BSV2.RAM.Main.Job
