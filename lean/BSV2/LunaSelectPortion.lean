import BSV2.LunaSelectBase

/-! Lift the signed address partition to the actual packed operator. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X}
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β : ℕ}

theorem sum_portion_above (z : WideJob p d b) (v : Request) (adj : Bool)
    (β : ℕ) (hb : 0 < β) (hr : 2^(SparseCount.root (axes z) (ell z.val.n) β) ≤ axes z)
    (D : Plate z) :
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z v adj (targets z v β i) D) =
    portion z v adj (Coding.strip (rankAt z) (SparseCount.above (scores z v) univ β)) D := by
  funext g x l
  simp only [Finset.sum_apply, portion, fragment]
  cases adj with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs := congrFun (Coding.sum_pick_assigned (e:=rankAt z) (scores z v) (centered z v)
      (ell_pos _) hb (height_lt _) (axes_le z) (axes_pow z) hr
      ((action z v).mulVec (fun y => D g y l))) x
    simpa only [Finset.sum_apply, targets, axes] using hs
  | true =>
    simp only [↓reduceIte]
    have hs := Coding.sum_pick_assigned (e:=rankAt z) (scores z v) (centered z v)
      (ell_pos _) hb (height_lt _) (axes_le z) (axes_pow z) hr (fun y => D g y l)
    change (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      (action z v).transpose.mulVec
        (Row.pick (targets z v β i) (fun y => D g y l)) x) =
      (action z v).transpose.mulVec
        (Row.pick (Coding.strip (rankAt z) (SparseCount.above (scores z v) univ β))
          (fun y => D g y l)) x
    rw [← hs]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl

end WideJob
end
end BSV2.RAM.Main.Job

