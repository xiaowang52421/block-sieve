import BSV2.LunaMovesEdgeValue
import BSV2.GenDetect

/-! Generate the scalar coefficient of an accepted forward shear edge. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.SparseCount BSV2.Tensor
open scoped Classical
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {β : X → ℕ}
  {P : ∀ x, AxisPlan (u x)} {M : ∀ x, MapAt (u x)}
  {Q : ∀ x, Pairs ((engine p d b).grid (u x))}
  {a : ∀ x, Fin (points (u x))} {w : ∀ x, Fin (moveCount (u x) (β x))}
  {j k : ∀ x, Fin (rankAt (u x))}

noncomputable section

theorem lunaEdgeCalc (hP : ∀ x, P x = pairPlan (Q x))
    (hM : ∀ x, M x = (shearStep (Q x) (ambient (u x))).act)
    (hc : ∀ x, visits (u x) (P x) (β x) (a x) (w x))
    (cj : Calc Ξ (fun x => (j x).val)) (ck : Calc Ξ (fun x => (k x).val)) :
    Calc Ξ (fun x => (edgeEntry (u x) (P x) (M x) (β x) (a x) (w x) (j x) (k x)).val) := by
  apply (((cj.test ck).ite (.const 1) (.const 0))).congr
  intro x
  rw [lunaEdgeValue (u x) (P x) (M x) (Q x) (hP x) (hM x) (a x) (w x) (hc x) (j x) (k x)]
  by_cases he : j x = k x
  · simp [he, ZMod.val_one]
  · have hv : (j x).val ≠ (k x).val := fun h => he (Fin.ext h)
    simp [he, hv]

end
end BSV2.RAM.Main.Job.WideJob
