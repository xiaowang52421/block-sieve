import BSV2.LunaMovesSectionPlan
import BSV2.LunaMovesShearChoices

/-! The actual odd-step successor is an atlas point. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {r β : X → ℕ}
  {Y : ∀ x, SparseCount.Address ((engine p d b).grid (u x))}
  {k : ∀ x, Fin ((axes (u x)+1)^(β x))}

noncomputable section

theorem lunaSectionMove_point (w : Link (wideEnv p d b) Ξ u)
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    (q : ((engine p d b).atlas.scope w).Point Y)
    (cβ : Calc Ξ β) (hβ : Short Ξ.toFrame β)
    (hw : Wide Ξ.toFrame (fun x => (axes (u x)+1)^(β x)))
    (ck : Calc Ξ (fun x => (k x).val)) :
    ((engine p d b).atlas.scope w).Point (fun x => SparseCount.next
      (sectionStep (u x) (2*r x+1) (by rw [sectionProgram_length]; have := hr x; omega)).plan
      (Y x) (codeDecode (k x))) := by
  have v : ((engine p d b).atlas.scope w).Pairing
      (fun x => (engine p d b).reference (u x) (r x)) :=
    ((engine p d b).visible.scope w).pairing cr hr
  simp only [lunaSectionShear_plan (u _) (r _) (hr _)]
  exact q.move v cβ hβ hw ck

end
end BSV2.RAM.Main.Job.WideJob

