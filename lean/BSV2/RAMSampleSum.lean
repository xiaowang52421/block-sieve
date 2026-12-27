import BSV2.RAMSampleLoop

/-! The loop's exact visit bound separates one startup per band from the
sum of the actual scan charges for the chosen reference scoring. -/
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

open SparseCount (scan denseCap scanWork)
variable [Fact (1<p^(d+1))]

def sumScan (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request) :=
  ∑ j ∈ range (samples z v),
    scan (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) (scores z v)
      (ell z.val.n) v.width j

theorem series_sum (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z v =
      samples z v * (z.val.cold h+1) + v.groups*sumScan F z v := by
  unfold seriesFee sumScan
  have eq : samples z v * (z.val.cold h+1) =
      ∑ _j ∈ range (samples z v), (z.val.cold h+1) := by
    rw [sum_const,card_range,smul_eq_mul]
  rw [eq,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold bill
  rw [Nat.add_right_comm]
  rfl

theorem all_coords (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    SparseCount.extDegree p (samples z v)*seriesFee F h z v =
      SparseCount.extDegree p (samples z v)*(samples z v*(z.val.cold h+1)) +
        v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p := by
  rw [series_sum, mul_add, mul_left_comm _ v.groups]
  rfl

end WideJob
end

end BSV2.RAM.Main.Job
