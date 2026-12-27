import BSV2.LunaEdgesGridSheetWeight

/-! Index each ticket by the original physical row and a flattened triple. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section

variable {p d : ℕ} [Fact p.Prime] {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

def AtScale.entries (e : AtScale z v β i) (a j : ℕ) :=
  if ha : a < z.val.P.N then
    if hj : j < spanSize z v β then
      e.ticket (access z ⟨a,ha⟩) ((placeKey z v β).symm ⟨j,hj⟩)
    else 0
  else 0

theorem AtScale.lookup (e : AtScale z v β i) (a : Fin z.val.P.N) (w : Place z v β) :
    e.entries a.val (placeKey z v β w).val = e.ticket (access z a) w := by
  simp only [entries,a.isLt,(placeKey z v β w).isLt,↓reduceDIte,Fin.eta,
    Equiv.symm_apply_apply]

variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b}
  {q : X → Request} {s l : X → ℕ}

theorem Survey.span (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => spanSize (u y) (q y) (s y)) :=
  ⟨h.group_size.count.mul (h.bands_count.count.mul h.extension.count),
    h.group_size.small.mul (h.bands_count.small.mul h.extension.small)⟩

theorem Survey.rows (h : Survey Ξ u q s l) :
    Gen.Rows Ξ (fun y => (u y).val.P.N) (fun y => spanSize (u y) (q y) (s y))
      (fun y => (h.spec y).entries) := by
  intro Y Θ g t i ci hi Z Ω f v j cj hj
  let H := h.scope (t.trans v)
  let w z := (placeKey (u (g (f z))) (q (g (f z))) (s (g (f z)))).symm ⟨j z,hj z⟩
  let K := Book.fin H.group_size.count H.group_size.small
  let J := Book.fin H.bands_count.count H.bands_count.small
  let T := Book.fin H.extension.count H.extension.small
  have c : (K.prod (J.prod T)).Known w := by
    apply Calc.congr cj
    intro z
    exact (congrArg Fin.val ((placeKey (u (g (f z))) (q (g (f z))) (s (g (f z)))).apply_symm_apply
      ⟨j z,hj z⟩)).symm
  have e := H.ticket_run (R:=fun z => ⟨i (f z),hi (f z)⟩) (ci.scope v) (w:=w)
    c.fst.calc c.snd.fst.calc c.snd.snd.calc
  apply e.congr
  intro z
  simp only [AtScale.entries,hi (f z),hj z,↓reduceDIte]
  rfl

end
end BSV2.RAM.GridRun.Job.WideJob

