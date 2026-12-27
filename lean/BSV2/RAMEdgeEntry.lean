import BSV2.RAMEdgeRank
import BSV2.LunaEdgesForward

/-! A candidate is specified by two encoded indices. Entries requires an actual generator for each accepted pair of coordinates. -/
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
abbrev AxisPlan (z : WideJob p d b) := SparseCount.Layer ((engine p d b).grid z)
abbrev MapAt (z : WideJob p d b) :=
  Row.Op ((engine p d b).grid z) (rankAt z) (ZMod (p^(d+1)))

def moved (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (i : Fin (points z)) (w : Fin (moveCount z β)) : AddressAt z :=
  SparseCount.next P ((code z).symm i) (codeDecode w)

def visits (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (i : Fin (points z)) (w : Fin (moveCount z β)) : Prop :=
  codeDecode w ∈ choices P β ((code z).symm i)

def edgeEntry (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z) (β : ℕ)
    (i : Fin (points z)) (w : Fin (moveCount z β)) (j k : Fin (rankAt z)) :=
  M (moved z P β i w,j) ((code z).symm i,k)

def Entries (Γ : Frame X) (u : X → WideJob p d b)
    (M : ∀ i, MapAt (u i)) (x y : ∀ i, AddressAt (u i)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ j k : ∀ i, Fin (rankAt (u (f i))), Frozen Δ (fun i => (j i).val) →
    Frozen Δ (fun i => (k i).val) →
    Generated Δ (fun i => u (f i))
      (fun i => (M (f i) (y (f i),j i) (x (f i),k i)).val)

theorem Entries.scope {M : ∀ i, MapAt (u i)} {x y : ∀ i, AddressAt (u i)}
    (a : Entries Γ u M x y) (v : Live Γ Δ g) :
    Entries Δ (fun i => u (g i)) (fun i => M (g i)) (fun i => x (g i)) (fun i => y (g i)) :=
  fun _ _ _ t => a (v.trans t)

end WideJob
end

end BSV2.RAM.Main.Job
