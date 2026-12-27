import BSV2.RAMEdgeGuard
import BSV2.LunaScaleRank

/-! A generated scalar may use polynomial preparatory time on each visited edge. Its code must work after every live extension. -/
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

def Generated (Γ : Frame X) (u : X → WideJob p d b) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f → ∀ ⦃r : Y → ℕ⦄,
    Quick Δ r → ∃ k : ℕ, Work Δ (fun y => limit (u (f y)).val.n^k)
      (fun y w => Above (r y) (Δ.mem y) w ∧ w (r y) = a (f y))

variable {a : X → ℕ}
namespace Generated

theorem scope (h : Generated Γ u a) (t : Live Γ Δ g) :
    Generated Δ (fun y => u (g y)) (fun y => a (g y)) :=
  fun _ _ _ v _ hr => h (t.trans v) hr

theorem of_calc (t : Live (frame p d b) Γ (fun y => (u y).val))
    (compute : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄ (v : Live Γ Δ f)
      ⦃r : Y → ℕ⦄ (hr : Quick Δ r),
      Calc (((warm p d b).view (t.trans v)).openAt hr.wide) (fun y => a (f y))) :
    Generated Γ u a := by
  intro Y Δ f v r hr
  obtain ⟨k,q⟩ := ((warm p d b).view (t.trans v)).execute hr (Strip.one (compute v hr)).output
  exact ⟨k,q.post fun _ _ h => ⟨⟨_,h.1⟩,h.2⟩⟩

theorem run (h : Generated Γ u a) (hr : Quick Γ loc) (R : X → ℕ) :
    Scaled Γ (fun y => limit (u y).val.n) R
      (fun y w => Above (loc y) (Γ.mem y) w ∧ w (loc y)=a y) := by
  obtain ⟨k,w⟩ := h (.refl Γ) hr
  exact ⟨k,w.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

end Generated

end WideJob
end

end BSV2.RAM.Main.Job
