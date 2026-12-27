import BSV2.RAMSheetSurvey

/-! The code builder derives every table dimension from the scale and the common RAM registers. -/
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
namespace Survey

omit [Fact (1<p^(d+1))] in
theorem grid (h : Survey Ξ u q s l) : Curve.Ready Ξ (fun y => axes (u y)) :=
  ⟨(engine p d b).atlas.count.scope h.link,h.link.short (engine p d b).atlas.short⟩

omit [Fact (1<p^(d+1))] in
theorem width (h : Survey Ξ u q s l) : Calc Ξ (fun y => (q y).width) :=
  (h.scale.dyadic h.grid.small (fun y => validScale_length (h.spec y).valid)).congr
    fun y => (h.spec y).width.symm

omit [Fact (1<p^(d+1))] in
theorem bands_count (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => samples (u y) (q y)) :=
  ⟨h.grid.count.quot h.width (fun y => (h.spec y).width_pos),
    h.grid.small.mono fun _ => Nat.div_le_self ..⟩

omit [Fact (1<p^(d+1))] in
theorem group_size (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => blockCount (u y) (q y) (s y)) :=
  ⟨(settings.ell.scope h.link).multiplicity h.bound h.small h.width
    (fun _ => ell_pos _) (fun y => (h.spec y).width_pos),
    h.bands_count.small.mono fun y => (h.spec y).count⟩

omit [Fact (1<p^(d+1))] in
theorem extension (h : Survey Ξ u q s l) :
    Curve.Ready Ξ (fun y => aux (u y) (q y)) := h.bands_count.rank_size p d

end Survey

end WideJob
end

end BSV2.RAM.Main.Job
