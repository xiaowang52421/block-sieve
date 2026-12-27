import BSV2.RAMTourBody

/-! One command computes a complete signed sweep. It takes only the scale-independent request and the layer parameters. -/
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

namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}
  {adj : Bool}

theorem run (adj : Bool)
    (sep : ∀ y, DisjointTour (u y) (src y) (dst y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => tourFee F h (u y) (q y) (s y)) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + tourValue (u y) (q y) (s y) adj (D y)) (Γ.mem y) w) := by
  have body' := T.body adj D A₀ sep
  have init y : AtIndex (u y) (q y) (s y) adj (src y) (dst y) (loc y)
      (D y) (A₀ y) (Γ.mem y) 0 (Γ.mem y) := by
    dsimp only [AtIndex]
    rw [running_zero]
    exact start_tour (prior y) (input y) (old y)
  refine (Work.walk ((scale_reg T.live).add (.const 1)) init body').post ?_ |>.mono ?_
  · intro y w hw
    dsimp only [AtIndex] at hw
    rw [running_last] at hw
    exact hw
  intro y
  exact (tour_fee F h (u y) (q y) (s y)).le

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
