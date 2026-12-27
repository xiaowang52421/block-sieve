import BSV2.RAMSheetScale

/-! The reference clock and physical CRT address give an actual test for every assigned row in the main job. -/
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

structure Survey (Ξ : Scope X) (u : X → WideJob p d b) (q : X → Request) (s l : X → ℕ) where
  link : Link (wideEnv p d b) Ξ u
  clock : Calc Ξ (fun y => (q y).ref)
  before : ∀ y, (q y).ref<clockAt (u y)
  neg : Calc Ξ (fun y => (q y).neg.toNat)
  scale : Calc Ξ l
  bound : Calc Ξ s
  small : Short Ξ.toFrame s
  spec : ∀ y, AtScale (u y) (q y) (s y) (l y)

namespace Survey

def scope (h : Survey Ξ u q s l) (t : Link Ξ Θ g) :
    Survey Θ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y)) (fun y => l (g y)) :=
  ⟨h.link.trans t,h.clock.scope t,fun _ => h.before _,h.neg.scope t,h.scale.scope t,
   h.bound.scope t,t.short h.small,fun _ => h.spec _⟩

theorem marks (h : Survey Ξ u q s l) (c : Calc Ξ (fun y => (R y).val)) :
    Marks Ξ (fun y => axes (u y)) (fun y => SparseCount.axisValue (scores (u y) (q y))
      (access (u y) (R y))) := by
  have v := ((engine p d b).visible.scope h.link).pairing h.clock h.before
  exact v.marks ((engine p d b).label h.link R c) h.neg

theorem assigned_test (h : Survey Ξ u q s l) (c : Calc Ξ (fun y => (R y).val)) :
    Detect Ξ (fun y => access (u y) (R y) ∈ rowsAt (u y) (q y) (s y) (l y)) :=
  (h.marks (R:=R) c).assigned_row (m:=fun y => Axis.count
    ((settings (p:=p) (d:=d) (b:=b)).design 0 (u y)).moduliList.length)
    (I:=fun y => (engine p d b).grid (u y)) (settings.ell.scope h.link) h.bound h.small
    (fun _ => ell_pos _) h.scale (fun y => (h.spec y).valid)

end Survey

end WideJob
end

end BSV2.RAM.Main.Job
