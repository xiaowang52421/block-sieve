import BSV2.LunaSectionMapsGen
import BSV2.LunaSectionPlanPoint

/-! Wide-job specialization with the plan and matrix supplied separately.
The hypotheses identify them with the generated monomial layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Appendix.Gen.Emit Gen BSV2.Tensor BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
  {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {Y : ∀ x, Address ((engine p d b).grid (u x))}
  {r : X → ℕ}

theorem sectionMapEntry_calc (w : Link (wideEnv p d b) Ξ u)
    (y : ((engine p d b).atlas.scope w).Point Y)
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    {j k : ∀ x, Fin (rankAt (u x))}
    (cj : Calc Ξ (fun x => (j x).val)) (ck : Calc Ξ (fun x => (k x).val))
    (S : ∀ x, Layer ((engine p d b).grid (u x)))
    (M : ∀ x, Row.Op ((engine p d b).grid (u x)) (rankAt (u x)) (ZMod (p^(d+1))))
    (hs : ∀ x, S x = Mono.plan (fun i => (((engine p d b).ticks (u x) i (r x))).asMono))
    (hm : ∀ x, M x = (ambient (u x)).expandMatrix
      (Tensor.product (Mono.axes (fun i => (((engine p d b).ticks (u x) i (r x))).asMono)))) :
    Calc Ξ (fun x => (M x ((S x).mono (Y x), j x) (Y x, k x)).val) :=
  ((engine p d b).visible.scope w).sectionMonoMap y cr hr cj ck S M hs hm

end BSV2.RAM.Main.Job.WideJob
