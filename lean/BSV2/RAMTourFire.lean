import BSV2.RAMTourSetup

/-! Perform the charged branch at an accepted index, with exact read and write regions. -/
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

theorem fire (adj : Bool)
    (hl : Frozen Γ l)
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)))
    (ok : ∀ y, l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => stepFee F h (u y) (q y) (s y) (l y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + stepValue (u y) (q y) (s y) adj (D y) (l y))) := by
  have E := dispatch_express (u:=u) T.live T.req hl ok hk
  have R := plate_run (u:=u) F adj h T.live E T.address hl T.beta
    (fun y => dispatch_valid (q y) (ok y)) (fun y => (T.space y).bound)
    (fun y => (T.space y).room _ (ok y)) prior (fun y => (T.space y).cap)
    (fun y => dispatch_fit ..) T.input T.output T.source T.target input old
  refine (R.mono (S:=fun y => stepFee F h (u y) (q y) (s y) (l y)) ?_).post ?_
  · intro y
    rw [stepFee,ite_eq_left (ok y)]
  intro y w hw
  rw [stepValue,ite_eq_left (ok y)]
  exact hw

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
