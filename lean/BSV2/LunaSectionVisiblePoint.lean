import BSV2.LunaSectionMono
import BSV2.LunaScaleMonomial

namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit Gen BSV2.Tensor BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
  {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {Y : ∀ x, Address ((engine p d b).grid (u x))}
  {r : X → ℕ}

theorem sectionParallelPoint (w : Link (wideEnv p d b) Ξ u)
    (y : ((engine p d b).atlas.scope w).Point Y)
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x)) :
    ((engine p d b).atlas.scope w).Point
      (fun x => (Mono.parallel (fun i => (((engine p d b).ticks (u x) i (r x))).asMono)).perm
        (Y x)) :=
  ((engine p d b).visible.scope w).monoPoint y cr hr

end BSV2.RAM.Main.Job.WideJob
