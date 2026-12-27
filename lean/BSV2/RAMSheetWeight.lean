import BSV2.RAMSheetSize

/-! Compute a matrix coefficient directly from a CRT row number using only the specified call registers. -/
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

theorem Survey.weight (h : Survey Ξ u q s l) (ci : Calc Ξ (fun y => (R y).val))
    (hr : ∀ y, access (u y) (R y) ∈ rowsAt (u y) (q y) (s y) (l y))
    {t : ∀ y, OutputAt (u y) (q y) (s y)} {c : ∀ y, InputAt (u y) (q y)}
    (ct : Calc Ξ (fun y => (t y).val)) (cj : Calc Ξ (fun y => (c y).1.val))
    (ck : Calc Ξ (fun y => (c y).2.val)) :
    Residue Ξ (fun y => (h.spec y).matrixAt _ (hr y) (t y) (c y)) := by
  have H := h.marks (R:=R) ci
  let ok y := (h.spec y).enough _ (hr y)
  have P := H.slots (ok:=ok) h.width (settings.ell.scope h.link) (fun y => (h.spec y).width_pos)
  exact Slots.constant_run P h.bands_count h.group_size (fun y => (ok y).injective)
    (a:=t) (j:=fun y => (c y).1) (r:=fun y => (c y).2) ct cj ck

end WideJob
end

end BSV2.RAM.Main.Job
