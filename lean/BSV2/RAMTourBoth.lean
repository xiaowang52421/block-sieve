import BSV2.RAMTourPair

/-! Accumulate both tails into the same physical array without losing the inputs or the address tables. -/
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

theorem combine (adj : Bool)
    (sep : ∀ y, DisjointTour (u y) (src y) (dst y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => bothFee F h (u y) (q y) (s y)) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + bothValue (u y) (q y) (s y) adj (D y)) (Γ.mem y) w) := by
  refine ((T.sign false).run adj sep prior input old).seq
    (S:=fun y => tourFee F h (u y) {q y with neg:=true} (s y)) ?_
  intro Y Δ f t R
  let B y := A₀ (f y) + tourValue (u (f y)) {q (f y) with neg:=false} (s (f y)) adj (D (f y))
  refine (((T.sign true).scope t).run (D:=fun y => D (f y)) (A₀:=B) adj
    (fun y => sep (f y)) (fun y => (R y).state) (fun y => (R y).input)
    (fun y => (R y).acc)).post ?_
  intro y w hw
  rw [bothValue,← add_assoc]
  exact (R y).next hw

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
