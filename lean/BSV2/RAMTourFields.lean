import BSV2.RAMTourRequest

/-! Separate the generic update of a register block from the concrete grid dimensions. -/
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

omit [Fact (1<p^(d+1))]

theorem register_shape {k l : X → ℕ} (E : Express Γ q)
    (hk : Frozen Γ k) (hl : Frozen Γ l) :
    Express Γ (fun y => {q y with groups := k y, width := l y}) :=
  ⟨E.origin,E.lo,E.hi,E.ref,hk,hl,E.band,E.neg,E.adj,E.rev⟩

theorem width_from_grid {m L : X → ℕ} (h : Wide Γ m) (hl : Frozen Γ l)
    (hi : ∀ y, l y ∈ validScales (m y) (L y) (s y)) : Frozen Γ (fun y => 2^l y) := by
  have hb : Wide Γ (fun y => 2^l y) := h.mono fun y => validScale_length (hi y)
  exact fun _ _ _ r => (hl r).twoPow (r.wide hb)

theorem grid_wide (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Wide Γ (fun y => axes (u y)) :=
  ((Bound.const 2).mul (shape.height t).wide).mono fun y => axes_le (u y)

theorem dispatch_groups (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hf : ∀ y, l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y))
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y))) :
    Frozen Γ (fun y => chunks (u y).val.P.r
      (SparseCount.need (ell (u y).val.n) (s y) (2^l y) * (u y).val.lanes)) := by
  have hK := weight_frozen (m:=fun y => axes (u y)) (l:=fun y => ell (u y).val.n)
    (β:=s) (i:=l) hk hf
  have hg := group_frozen (shape.rows.scope t) hK (width.scope t)
    (fun y => SparseCount.need_pos (ell (u y).val.n) (s y) (2^l y))
    (fun y => shape.pos (u y).val)
  exact hg

end WideJob
end

end BSV2.RAM.Main.Job
