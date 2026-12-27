import BSV2.RAMSheetGenerate

/-! Read the generated sizes once and preserve them in the program registers across the continuation. -/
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

variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
omit [Fact (1<p^(d+1))]

theorem use_title {R : X → ℕ} {P : X → Mem → Prop}
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (ha : Quick Γ loc)
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y))
    (T : ∀ y, title (u y) (q y) (s y) (loc y) (Γ.mem y))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      Sizes Δ (fun y => u (f y)) (fun y => q (f y)) (fun y => s (f y)) →
      Work Δ (fun y => R (f y)) (fun y => P (f y))) : Work Γ R P := by
  have hw : Wide Γ (fun y => samples (u y) (q y)) :=
    ((Bound.const 2).mul (shape.height t).wide).mono
      fun y => (Nat.div_le_self ..).trans (axes_le (u y))
  have ck := ha.read (fun y => (T y).1) (hw.mono fun y => (spec y).count)
  have cn := (ha.add (.const 1)).read (fun y => (T y).2.1) hw
  have cu := ((ha.add (.const 1)).add (.const 1)).read (fun y => (T y).2.2.1)
    (((Bound.const 4).mul (scale_reg t).wide).mono fun y => (sample_size (u y) (q y)).1)
  refine Work.bind ck ?_
  intro Y Δ f a k
  refine Work.bind (cn.scope a) ?_
  intro Z Θ g b' n
  refine Work.bind (cu.scope (a.trans b')) ?_
  intro W Ψ j c r
  exact next ((a.trans b').trans c) ⟨k.scope (b'.live.trans c.live),n.scope c.live,r⟩

end WideJob
end

end BSV2.RAM.Main.Job
