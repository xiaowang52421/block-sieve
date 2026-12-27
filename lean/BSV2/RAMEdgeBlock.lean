import BSV2.RAMEdgeCoordinate

/-! Visit each local matrix coordinate with two counted loops over the extension rank. -/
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

def edgeBlock (adj : Bool) (z : WideJob p d b) (M : MapAt z) (D : Plate z)
    (x y : AddressAt z) : Plate z :=
  ∑ j : Fin (rankAt z), ∑ k : Fin (rankAt z), edgePlateStep adj z M D x y j k

theorem EdgeSpace.block (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (e : Entries Γ u M x y)
    (hx : Frozen Γ (fun i => (code (u i) (x i)).val))
    (hy : Frozen Γ (fun i => (code (u i) (y i)).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => edgeBlock adj (u i) (M i) (D i) (x i) (y i)) := by
  unfold edgeBlock
  refine Accrues.rankSum (u:=u) (K:=fun i j =>
    ∑ k, edgePlateStep adj (u i) (M i) (D i) (x i) (y i) j k) E.live ?_
  intro Y Δ f v H j hj
  have L := E.scope v H
  refine Accrues.rankSum (u:=fun i => u (f i)) (K:=fun i k =>
    edgePlateStep adj (u (f i)) (M (f i)) (D (f i)) (x (f i)) (y (f i)) (j i) k) L.live ?_
  intro Z Θ g r G k hk
  exact (L.scope r G).coordinate adj (e.scope (v.trans r)) (hx.scope (v.trans r))
    (hy.scope (v.trans r)) (fun i => j (g i)) k (hj.scope r) hk

end WideJob
end

end BSV2.RAM.Main.Job
