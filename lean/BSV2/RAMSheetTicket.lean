import BSV2.RAMSheetEntry

/-! The activity test guards the coefficient calculation. Inactive addresses always emit zero. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

variable {Ξ : Scope X} {Θ : Scope Y} {q : X → Request} {s l : X → ℕ}
  {R : ∀ y, Fin (u y).val.P.N}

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

end WideJob
end

end BSV2.RAM.Main.Job
