import BSV2.RAMTourFields

/-! The scale request is computed from live registers. No dimension is supplied as advice. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

omit [Fact (1<p^(d+1))] in
theorem dispatch_express (t : Live (frame p d b) Γ (fun y => (u y).val))
    (E : Express Γ q) (hl : Frozen Γ l)
    (hf : ∀ y, l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y))
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))) :
    Express Γ (fun y => dispatch (u y) (q y) (s y) (l y)) := by
  have hw := width_from_grid (grid_wide (u:=u) t) hl
    (L:=fun y => ell (u y).val.n) (s:=s) hf
  have hg := dispatch_groups (u:=u) t hf hk
  exact register_shape E hg hw

end WideJob
end

end BSV2.RAM.Main.Job
