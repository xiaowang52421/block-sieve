import BSV2.LunaSpaceGridTourFields

/-! Produce the full dispatched request from the live registers. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l : X → ℕ}

theorem dispatch_express (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (hl : Frozen Γ l)
    (hf : ∀ y, l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y))
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))) :
    Express Γ (fun y => dispatch (u y) (q y) (s y) (l y)) := by
  have hw := width_from_grid (grid_wide (u:=u) t) hl
    (L:=fun y => ell (u y).val.n) (s:=s) hf
  have hg := dispatch_groups (u:=u) t hf hk
  exact register_shape E hg hw

end
end BSV2.RAM.GridRun.Job.WideJob
