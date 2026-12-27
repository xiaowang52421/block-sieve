import BSV2.LunaSelectGridSteps
import BSV2.LunaSelectGenericAnswer

/-! Instantiate the single-layer calculation on the emitted grid program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount BSV2.Tensor
variable {p d : ℕ} {b : Family p d} [Fact (1<p^(d+1))]
  {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {r β : X → ℕ}
  {a : ∀ x, Fin (points (u x))} {k : ∀ x, Fin ((axes (u x)+1)^(β x))}
noncomputable section

theorem sectionEvenAnswer (t : Link (wideEnv p d b) Ξ u)
    (ca : Calc Ξ (fun x => (a x).val)) (ha : Wide Ξ.toFrame (fun x => points (u x)))
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    (ck : Calc Ξ (fun x => (k x).val)) :
    Atlas.NormalAnswer Ξ (fun x => (u x).val.P.keys)
      (fun x => (sectionStep (u x) (2*r x) (by rw [sectionProgram_length]; have := hr x; omega)).plan)
      (fun x => (sectionStep (u x) (2*r x) (by rw [sectionProgram_length]; have := hr x; omega)).act)
      β a k :=
  ((engine p d b).visible.scope t).monoAnswerAt ca ha cr hr ck _ _
    (fun x => sectionStep_even_plan (u x) (r x) (hr x))
    (fun x => sectionStep_even_act (u x) (r x) (hr x))

theorem sectionOddAnswer (t : Link (wideEnv p d b) Ξ u)
    (ca : Calc Ξ (fun x => (a x).val)) (ha : Wide Ξ.toFrame (fun x => points (u x)))
    (cr : Calc Ξ r) (hr : ∀ x, r x < clockAt (u x))
    (cβ : Calc Ξ β) (sβ : Short Ξ.toFrame β)
    (hw : Wide Ξ.toFrame (fun x => (axes (u x)+1)^(β x)))
    (ck : Calc Ξ (fun x => (k x).val)) :
    Atlas.NormalAnswer Ξ (fun x => (u x).val.P.keys)
      (fun x => (sectionStep (u x) (2*r x+1) (by rw [sectionProgram_length]; have := hr x; omega)).plan)
      (fun x => (sectionStep (u x) (2*r x+1) (by rw [sectionProgram_length]; have := hr x; omega)).act)
      β a k :=
  ((engine p d b).visible.scope t).shearAnswerAt ca ha cr hr cβ sβ hw ck _ _
    (fun x => sectionStep_odd_plan (u x) (r x) (hr x))
    (fun x => sectionStep_odd_act (u x) (r x) (hr x))

end
end BSV2.RAM.GridRun.Job.WideJob
