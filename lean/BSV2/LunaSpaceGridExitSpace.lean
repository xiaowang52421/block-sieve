import BSV2.LunaSpaceGridExitRequest
import BSV2.LunaScaleGridSpace
import BSV2.GridRunPrior
import BSV2.GridRunLayer

/-! The projection uses the same polynomial reserve for every interval and sign. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {F : Kernel (p^(d+1))}
variable {j loc src dst lo hi ref : X → ℕ} {D : ∀ y, Plate (u y)}

structure ProjectionSpace (Γ : Frame X) (u : X → WideJob p d b) (F : Kernel (p^(d+1)))
    (c : ℕ) (j loc : X → ℕ) where
  layer : SparseLayer Γ u F j
  temp : Frozen Γ loc
  start : ∀ y, baseAt (u y) ≤ loc y
  bound : ∀ y, loc y ≤ ((u y).val.n+2)^c
  cap : ∀ y, Capacity F (max c (passExponent b)+1) 4 (u y)
  prior : ∀ y, Prior (u y) (Γ.mem y)

namespace ProjectionSpace
variable {c : ℕ}
variable (W : ProjectionSpace Γ u F c j loc)

def tour (rev : Bool) (E : EdgeSpace Γ u src dst loc D)
    (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) :
    Tour Γ u (fun y => projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev)
      (fun y => betaJ (u y) (j y)) loc src dst F (max c (passExponent b)+1) 4 :=
  ⟨W.layer.live,project_request rev W.layer.live W.temp ha hb hr,
    W.layer.beta,W.temp,E.read,E.write,E.lo,E.hi,fun y =>
      ⟨W.start y,(W.layer.sparse y).2.1,betaJ_le _ _,W.cap y,fun _ hi =>
        fits_pass (dispatch_valid _ hi) rfl (W.start y) (W.bound y) rfl (ht y)⟩⟩

def scope (t : Live Γ Δ g) (prior : ∀ y, Prior (u (g y)) (Δ.mem y)) :
    ProjectionSpace Δ (fun y => u (g y)) F c (fun y => j (g y)) (fun y => loc (g y)) :=
  ⟨W.layer.scope t,W.temp.scope t,fun _ => W.start _,fun _ => W.bound _,fun _ => W.cap _,prior⟩

end ProjectionSpace
end
end BSV2.RAM.GridRun.Job.WideJob



