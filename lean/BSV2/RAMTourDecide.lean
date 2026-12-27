import BSV2.RAMTourInactive
import BSV2.RAMWorkGuard

/-! The branch tests the generated multiplicity. At zero it really skips the pass and preserves memory. -/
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

theorem decide_step (adj : Bool)
    (hl : Frozen Γ l)
    (hk : Frozen Γ (fun y => scaleWeight (axes (u y)) (ell (u y).val.n) (s y) (l y)))
    (prior : ∀ y, Prior (u y) (Γ.mem y))
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => stepFee F h (u y) (q y) (s y) (l y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + stepValue (u y) (q y) (s y) adj (D y) (l y))) := by
  let A y := l y ∈ validScales (axes (u y)) (ell (u y).val.n) (s y)
  have ht : Test Γ A := marker_test (m:=fun y => axes (u y))
    (L:=fun y => ell (u y).val.n) (s:=s) (l:=l) hk
  refine Work.guard ht ?_ ?_
  · let v := (Γ.restrict (Subtype.val (p:=A))).live
    exact (T.scope v).fire (D:=fun y => D y.val) (A₀:=fun y => A₀ y.val) adj
      (hl.scope v) (hk.scope v) (fun y => y.property)
      (fun y => prior y.val) (fun y => input y.val) (fun y => old y.val)
  intro y no
  rw [step_none _ _ _ _ _ _ no,add_zero]
  exact ⟨Commit.refl _ _ _ _,old y⟩

end Tour

end WideJob
end

end BSV2.RAM.Main.Job
