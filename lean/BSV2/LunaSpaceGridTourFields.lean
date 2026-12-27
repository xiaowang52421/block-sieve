import BSV2.LunaSpaceGridTourRequest
import BSV2.LunaSpaceGridShape

/-! Shape fields of a dispatched request are available from the live header
and the scale weight. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {q : X → Request} {s l : X → ℕ}

theorem register_shape {k w : X → ℕ} (E : Express Γ q)
    (hk : Frozen Γ k) (hw : Frozen Γ w) :
    Express Γ (fun y => {q y with groups := k y, width := w y}) :=
  ⟨E.origin,E.lo,E.hi,E.ref,hk,hw,E.band,E.neg,E.adj,E.rev⟩

theorem width_from_grid {m L : X → ℕ} (h : Wide Γ m) (hl : Frozen Γ l)
    (hi : ∀ y, l y ∈ validScales (m y) (L y) (s y)) :
    Frozen Γ (fun y => 2^l y) := by
  have hb : Wide Γ (fun y => 2^l y) := h.mono fun y => SparseCount.validScale_length (hi y)
  exact fun _ _ _ r => (hl r).twoPow (r.wide hb)

theorem grid_wide (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Wide Γ (fun y => axes (u y)) :=
  ((Bound.const 2).mul ((Job.shape b).height.scope t).num.wide).mono fun y => axes_le (u y)

theorem dispatch_groups (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hf : ∀ y, l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y))
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))) :
    Frozen Γ (fun y => chunks (u y).val.P.r
      (SparseCount.need (ell (u y).val.n) (s y) (2^l y) * (u y).val.lanes)) := by
  have hK := weight_frozen (m:=fun y => axes (u y)) (l:=fun y => ell (u y).val.n)
    (β:=s) (i:=l) hk hf
  exact group_frozen ((Job.shape b).rows.scope t) hK ((Job.width b).scope t)
    (fun y => SparseCount.need_pos (ell (u y).val.n) (s y) (2^l y))
    (fun y => Boundary.lanes_pos ..)

end
end BSV2.RAM.GridRun.Job.WideJob

