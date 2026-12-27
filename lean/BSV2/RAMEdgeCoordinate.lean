import BSV2.RAMEdgeBitmap
import BSV2.LunaEdgesPlateDefs

/-! The reverse step exchanges the two storage coordinates and uses the same coefficient. -/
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

theorem EdgeSpace.coordinate (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (e : Entries Γ u M x y)
    (hx : Frozen Γ (fun i => (code (u i) (x i)).val))
    (hy : Frozen Γ (fun i => (code (u i) (y i)).val))
    (j k : ∀ i, Fin (rankAt (u i)))
    (hj : Frozen Γ (fun i => (j i).val)) (hk : Frozen Γ (fun i => (k i).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => edgePlateStep adj (u i) (M i) (D i) (x i) (y i) (j i) (k i)) := by
  let c i := M i (y i,j i) (x i,k i)
  have gen : Generated Γ u (fun i => (c i).val) := e (.refl Γ) j k hj hk
  refine Accrues.bind gen E.temp E.hi (scalar_fits Γ c) ?_
  intro Y Δ f t h hc
  have L := E.scope t h
  cases adj
  · exact L.add (fun i => x (f i)) (fun i => y (f i)) (fun i => j (f i))
      (fun i => k (f i)) (fun i => c (f i)) (hx.scope t) (hy.scope t)
      (hj.scope t) (hk.scope t) hc
  exact L.add (fun i => y (f i)) (fun i => x (f i)) (fun i => k (f i))
    (fun i => j (f i)) (fun i => c (f i)) (hy.scope t) (hx.scope t)
    (hk.scope t) (hj.scope t) hc

end WideJob
end

end BSV2.RAM.Main.Job
