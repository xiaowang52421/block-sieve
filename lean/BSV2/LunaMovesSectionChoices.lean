import BSV2.LunaMovesSectionPoint

/-! The canonical filter of the actual odd step can be tested by the RAM. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {r β : X → ℕ}
  {Y : ∀ x, SparseCount.Address ((engine p d b).grid (u x))}
  {k : ∀ x, Fin ((axes (u x)+1)^(β x))}

noncomputable section

theorem lunaSectionMove_choices (w : Link (wideEnv p d b) Ξ u)
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    (q : ((engine p d b).atlas.scope w).Point Y)
    (cβ : Calc Ξ β) (hβ : Short Ξ.toFrame β)
    (hw : Wide Ξ.toFrame (fun x => (axes (u x)+1)^(β x)))
    (ck : Calc Ξ (fun x => (k x).val)) :
    Detect Ξ (fun x => codeDecode (k x) ∈ choices
      (sectionStep (u x) (2*r x+1) (by rw [sectionProgram_length]; have := hr x; omega)).plan
      (β x) (Y x)) := by
  have v : ((engine p d b).atlas.scope w).Pairing
      (fun x => (engine p d b).reference (u x) (r x)) :=
    ((engine p d b).visible.scope w).pairing cr hr
  simp only [lunaSectionShear_plan (u _) (r _) (hr _)]
  exact v.choicesTest q cβ hβ hw ck

end
end BSV2.RAM.Main.Job.WideJob
