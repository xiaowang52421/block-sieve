import BSV2.RAMEdgeLoop

/-! Conditional updates pay for the test on every visit and reserve the full branch budget only where the test succeeds. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

theorem Accrues.guard {P : X → Prop} [DecidablePred P]
    (test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Test Δ (fun y => P (f y)))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => B (f y))) :
    Accrues Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then B y else 0) := by
  intro Y Δ f t A H
  have g := test t (fun y => (H y).1)
  refine Scaled.guard g ?_ ?_
  · let p := (Δ.restrict (Subtype.val (p:=fun y => P (f y)))).live
    have K := next (t.trans p) (fun y => (H y.val).1) (fun y => y.property)
    have r := K (.refl _) (fun y => A y.val)
      (fun y => ⟨Commit.refl _ _ _ _,(H y.val).2⟩)
    refine (r.mono ?_).post ?_
    · intro y
      dsimp only [Function.comp_apply,id_eq]
      rw [ite_eq_left y.property]
    intro y w h
    dsimp only
    rw [ite_eq_left y.property]
    exact h
  intro y no
  dsimp only
  rw [ite_eq_right no,add_zero]
  exact ⟨Commit.refl _ _ _ _,(H y).2⟩

end WideJob
end

end BSV2.RAM.Main.Job
