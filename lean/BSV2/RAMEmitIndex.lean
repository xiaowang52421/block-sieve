import BSV2.RAMEmitRound

/-! The emitted matrix and plan depend only on the instruction number, independently of the proof of the list bound. -/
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

open SparseCount (choices codeDecode)
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {j : X → ℕ} [Fact (1<p^(d+1))]

theorem step_plan_index (z : WideJob p d b) {i j : ℕ} (hi : i < (sectionProgram z).length)
    (hj : j < (sectionProgram z).length) (e : i = j) :
    (sectionStep z i hi).plan = (sectionStep z j hj).plan := by
  subst i
  rfl

theorem step_act_index (z : WideJob p d b) {i j : ℕ} (hi : i < (sectionProgram z).length)
    (hj : j < (sectionProgram z).length) (e : i = j) :
    (sectionStep z i hi).act = (sectionStep z j hj).act := by
  subst i
  rfl

namespace Round
variable (L : Round Γ u j s)

def plan (i : X) : AxisPlan (u i) := (sectionStep (u i) (j i) (L.valid i)).plan
def matrix (i : X) : MapAt (u i) := (sectionStep (u i) (j i) (L.valid i)).act

end Round

end WideJob
end

end BSV2.RAM.Main.Job
