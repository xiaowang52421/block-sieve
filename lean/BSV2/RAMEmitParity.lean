import BSV2.RAMEmitIndex

/-! Transport the instruction index as a whole and keep the synchronized matrix and plan together. -/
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

def scheduled (Γ : Frame X) (u : X → WideJob p d b) (j s : X → ℕ)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) :=
  Enumeration Γ u (fun i => (sectionStep (u i) (j i) (ok i)).plan)
    (fun i => (sectionStep (u i) (j i) (ok i)).act) s

theorem Phase.on_even (L : Phase Γ u r s)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) (eq : j = fun i => 2*r i) :
    scheduled Γ u j s ok := by
  subst j
  exact L.even

theorem Phase.on_odd (L : Phase Γ u r s)
    (ok : ∀ i, j i < (sectionProgram (u i)).length) (eq : j = fun i => 2*r i+1) :
    scheduled Γ u j s ok := by
  subst j
  exact L.odd

end WideJob
end

end BSV2.RAM.Main.Job
