import BSV2.LunaSectionVisiblePoint
import BSV2.LunaSectionPerm

namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit Gen BSV2.Tensor BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
  {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {Y : ∀ x, Address ((engine p d b).grid (u x))}
  {r : X → ℕ}

theorem sectionPlanPoint (w : Link (wideEnv p d b) Ξ u)
    (y : ((engine p d b).atlas.scope w).Point Y)
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    (S : ∀ x, Layer ((engine p d b).grid (u x)))
    (hs : ∀ x, S x = Mono.plan (fun i => (((engine p d b).ticks (u x) i (r x))).asMono)) :
    ((engine p d b).atlas.scope w).Point (fun x => (S x).mono (Y x)) :=
  Gen.Atlas.sectionPointOfPlans (h:=((engine p d b).atlas.scope w)) (Y:=Y)
    (fun x i => (((engine p d b).ticks (u x) i (r x))).asMono)
    S hs (sectionParallelPoint w y cr hr)

end BSV2.RAM.Main.Job.WideJob
