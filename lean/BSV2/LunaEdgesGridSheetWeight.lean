import BSV2.LunaEdgesGridSheetSurvey

/-! Generate the interpolation weight and its flagged ticket. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset Gen.Slots
noncomputable section

variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {q : X → Request} {s l : X → ℕ} {R : ∀ y, Fin (points (u y))}

theorem Survey.weight (h : Survey Ξ u q s l) (ci : Calc Ξ (fun y => (R y).val))
    (hr : ∀ y, access (u y) (R y) ∈ rowsAt (u y) (q y) (s y) (l y))
    {t : ∀ y, OutputAt (u y) (q y) (s y)} {c : ∀ y, InputAt (u y) (q y)}
    (ct : Calc Ξ (fun y => (t y).val)) (cj : Calc Ξ (fun y => (c y).1.val))
    (ck : Calc Ξ (fun y => (c y).2.val)) :
    Residue Ξ (fun y => (h.spec y).matrixAt _ (hr y) (t y) (c y)) := by
  have H := h.marks (R:=R) ci
  let ok y := (h.spec y).enough _ (hr y)
  let P := H.slots (ok:=ok) h.width ((grid_scale p d b).scope h.link)
    (fun y => (h.spec y).width_pos)
  exact Slots.constant_run P h.bands_count h.group_size (fun y => (ok y).injective)
    (a:=t) (j:=fun y => (c y).1) (r:=fun y => (c y).2) ct cj ck

theorem Survey.ticket_run (h : Survey Ξ u q s l) (ci : Calc Ξ (fun y => (R y).val))
    {w : ∀ y, Place (u y) (q y) (s y)}
    (ct : Calc Ξ (fun y => (w y).1.val)) (cj : Calc Ξ (fun y => (w y).2.1.val))
    (ck : Calc Ξ (fun y => (w y).2.2.val)) :
    Calc Ξ (fun y => (h.spec y).ticket (access (u y) (R y)) (w y)) := by
  apply (h.assigned_test (R:=R) ci).cases
  · intro Y Θ g t ht
    have r := (h.scope t).weight (R:=fun y => R (g y)) (ci.scope t) ht
      (t:=fun y => (w (g y)).1) (c:=fun y => (w (g y)).2)
      (ct.scope t) (cj.scope t) (ck.scope t)
    exact (r.val.add (.const 1)).congr fun y => by
      simp only [AtScale.ticket,ht y,↓reduceDIte]
  intro Y Θ g t ht
  exact (Calc.const 0).congr fun y => by simp only [AtScale.ticket,ht y,↓reduceDIte]

end
end BSV2.RAM.GridRun.Job.WideJob
