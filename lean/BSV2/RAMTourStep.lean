import BSV2.RAMTourRead

/-! Generate the marker from the loop registers, evaluate it, and charge both computation and the accepted pass. -/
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

end WideJob
end

end BSV2.RAM.Main.Job
