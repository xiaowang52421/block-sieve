import BSV2.GridRunTourState
import BSV2.LunaSpaceGridTourRead
import BSV2.LunaSelectGridWeight

/-! Read the scale marker, select the inactive or active command and iterate over all scales with an exact prefix sum. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
open SparseCount (validScales)
variable {src : X → ℕ}
variable [Fact p.Prime]

section
namespace Tour
variable (T : Tour Γ u q s loc src dst F c h)
include T
variable {D A₀ : ∀ y, Plate (u y)}
  {adj : Bool}

theorem step (adj : Bool) (hl : Frozen Γ l) (hi : ∀ y, l y ≤ ell (u y).val.n)
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => (u y).val.cold h + stepFee F h (u y) (q y) (s y) (l y))
    (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + stepValue (u y) (q y) (s y) adj (D y) (l y))) := by
  refine (compile_weight (u:=u) h T.live T.address.num hl T.beta
    (fun y => (T.space y).bound) (fun y => (T.space y).pos) hi).seq
    (S:=fun y => stepFee F h (u y) (q y) (s y) (l y)) ?_
  intro Y Δ f r H
  refine ((T.scope r).read_step (D:=fun y => D (f y)) (A₀:=fun y => A₀ (f y)) adj
    (hl.scope r) (fun y => (H y).2) (fun y => (prior _).advance (H y).1 (T.space _).start)
    (fun y => hold (input _) (H y).1 (T.source _))
    (fun y => hold (old _) (H y).1 (T.target _))).post ?_
  intro y w W
  obtain ⟨⟨m,r₀,r₁⟩,data⟩ := W
  exact ⟨⟨m,(H y).1.trans r₀,r₁⟩,data⟩

end Tour
end

section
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
end

section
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
  refine (Work.walk ((scale_reg b T.live).add (.const 1)) init body').post ?_ |>.mono ?_
  · intro y w hw
    dsimp only [AtIndex] at hw
    rw [running_last] at hw
    exact hw
  intro y
  exact (tour_fee F h (u y) (q y) (s y)).le

end Tour
end

end WideJob
end

end BSV2.RAM.GridRun.Job
