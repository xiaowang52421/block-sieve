import BSV2.RAMExitRequest
import BSV2.LunaSelectApply

/-! One polynomial region above the ordinary buffers suffices for all interval projection calls of this layer. -/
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

variable {lo hi ref j : X → ℕ} [Fact (1<p^(d+1))]

structure ProjectionSpace (Γ : Frame X) (u : X → WideJob p d b) (F : Provider (p^(d+1)))
    (c : ℕ) (j loc : X → ℕ) where
  layer : SparseLayer Γ u F j
  temp : Frozen Γ loc
  start : ∀ i, baseAt (u i) ≤ loc i
  bound : ∀ i, loc i ≤ ((u i).val.n+2)^c
  cap : ∀ i, Capacity F (max c 32+1) 4 (u i)
  prior : ∀ i, Prior (u i) (Γ.mem i)

namespace ProjectionSpace
variable (W : ProjectionSpace Γ u F c j loc)

def tour (rev : Bool) (E : EdgeSpace Γ u src dst loc D)
    (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) :
    Tour Γ u (fun y => projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev)
      (fun y => betaJ (u y) (j y)) loc src dst F (max c 32+1) 4 :=
  ⟨W.layer.live,project_request (u:=u) rev W.layer.live W.temp ha hb hr,
    W.layer.beta,W.temp,E.read,E.write,E.lo,E.hi,fun i =>
      TourSpace.place (W.cap i) (W.start i) (W.bound i) rfl (ht i)
        (W.layer.sparse i).2.1 (betaJ_le _ _)⟩

def scope (t : Live Γ Δ g) (prior : ∀ y, Prior (u (g y)) (Δ.mem y)) :
    ProjectionSpace Δ (fun y => u (g y)) F c (fun y => j (g y)) (fun y => loc (g y)) :=
  ⟨W.layer.scope t,W.temp.scope t,fun _ => W.start _,fun _ => W.bound _,fun _ => W.cap _,prior⟩

end ProjectionSpace

end WideJob
end

end BSV2.RAM.Main.Job
