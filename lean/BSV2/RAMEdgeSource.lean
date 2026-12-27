import BSV2.RAMEdgeCandidate

/-! Read the support flag before entering the loop over codes. Unmarked addresses perform no coefficient work. -/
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
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}

def sourceBlock (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (D : Plate z) (a : Fin (points z)) :=
  ∑ w : Fin (moveCount z β), contribution adj z P M β D a w

theorem EdgeSpace.source (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s) (ha : Frozen Γ (fun i => (a i).val)) :
    Accrues Γ u dst loc (fun i => ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1))
      (fun i => sourceBlock adj (u i) (P i) (M i) (s i) (D i) (a i)) := by
  refine Accrues.sum (u:=u) (U:=fun i _ => (u i).val.packs)
    (K:=fun i w => contribution adj (u i) (P i) (M i) (s i) (D i) (a i) w) N.count ?_
  intro Y Δ f t H w hw
  exact (E.scope t H).candidate (a:=fun i => a (f i)) (w:=w) adj (N.scope t) (ha.scope t) hw

def selectedBlock (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) (a : Fin (points z)) : Plate z :=
  if (code z).symm a ∈ S then sourceBlock adj z P M β D a else 0

variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

theorem EdgeSpace.select (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U)
    (ha : Frozen Γ (fun i => (a i).val)) :
    Accrues Γ u dst loc (fun i => if (code (u i)).symm (a i) ∈ U i then
      ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1) else 0)
      (fun i => selectedBlock adj (u i) (P i) (M i) (s i) (U i) (D i) (a i)) := by
  refine Accrues.guard (P:=fun i => (code (u i)).symm (a i) ∈ U i)
    (R:=fun i => ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1))
    (B:=fun i => sourceBlock adj (u i) (P i) (M i) (s i) (D i) (a i)) ?_ ?_
  · intro Y Δ f t H
    exact (F.scope t H).test (a:=fun i => a (f i)) (ha.scope t)
  intro Y Δ f t H _
  exact (E.scope t H).source (a:=fun i => a (f i)) adj (N.scope t) (ha.scope t)

end WideJob
end

end BSV2.RAM.Main.Job
