import BSV2.RAMExitFee
import BSV2.LunaReachResident
import BSV2.LunaSpaceLayout

/-! A partial description of the eight physical buffers. Only initialized slots have a value. Each transition must preserve the chart and all prefix flags. -/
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

abbrev Buffers (z : WideJob p d b) := ℕ → Option (Plate z)

def putAt {z : WideJob p d b} (C : Buffers z) (k : ℕ) (D : Plate z) : Buffers z :=
  fun i => if i = k then some D else C i

def emptyAt (z : WideJob p d b) : Buffers z := fun _ => none

def Stores (z : WideJob p d b) (rev : Bool) (j : ℕ) (C : Buffers z) (m : Mem) :=
  ResidentRows z rev j m ∧
  ∀ k, k < 8 → ∀ D, C k = some D → Groups (code z) m (slotAt z k) D

def Transition (Γ : Frame X) (u : X → WideJob p d b) (rev : Bool) (j : X → ℕ)
    (C C' : ∀ i, Buffers (u i)) (R : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    (∀ i, Stores (u (f i)) rev (j (f i)) (C (f i)) (Δ.mem i)) →
    Work Δ (fun i => R (f i)) (fun i w =>
      Above (baseAt (u (f i))) (Δ.mem i) w ∧
      Stores (u (f i)) rev (j (f i)) (C' (f i)) w)

structure Stage (Γ : Frame X) (u : X → WideJob p d b) (F : Provider (p^(d+1))) (c : ℕ)
    (j : X → ℕ) where
  layer : SparseLayer Γ u F j
  bound : ∀ i, tempAt (u i) ≤ ((u i).val.n+2)^c
  cap : ∀ i, Capacity F (max c 32+1) 4 (u i)

end WideJob
end

end BSV2.RAM.Main.Job
