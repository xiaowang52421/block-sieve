import BSV2.RAMTourIndex

/-! The varying cost and semantic loop invariant are preserved together at each actual visit. -/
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

theorem body (adj : Bool) (D A₀ : ∀ y, Plate (u y))
    (sep : ∀ y, DisjointTour (u y) (src y) (dst y)) :
    Work.Step Γ (fun y => ell (u y).val.n+1)
      (fun y => AtIndex (u y) (q y) (s y) adj (src y) (dst y) (loc y) (D y) (A₀ y) (Γ.mem y))
      (fun y i => (u y).val.cold h + stepFee F h (u y) (q y) (s y) i) := by
  intro Y Δ f t i ci hi r
  refine ((T.scope t).step (D:=fun y => D (f y))
    (A₀:=fun y => running (u (f y)) (q (f y)) (s (f y)) adj (D (f y)) (A₀ (f y)) (i y))
    adj ci (fun y => Nat.le_of_lt_succ (hi y))
    (fun y => (r y).state) (fun y => (r y).input) (fun y => (r y).acc)).post ?_
  intro y w hw
  dsimp only [AtIndex]
  rw [running_succ]
  exact (r y).update (sep _) (T.source _) (T.target _) hw

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
