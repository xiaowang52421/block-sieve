import BSV2.RAMSampleMerge

/-! The packed scan pays setup once per band, with exactly the core term in the counting argument. -/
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

open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open SparseCount (assigned need)
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request}
open SparseCount (scanWork denseCap extDegree)

theorem merged_bill (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z (v.expand (extDegree p (samples z v))) =
      samples z v*(z.val.cold h+1) +
        v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p := by
  rw [series_sum]
  change _ + (extDegree p (samples z v)*v.groups)*sumScan F z v =
    _ + v.groups*(extDegree p (samples z v)*sumScan F z v)
  rw [mul_comm _ v.groups,mul_assoc]
  rfl

end WideJob
end

end BSV2.RAM.Main.Job
