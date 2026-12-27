import BSV2.RAMSampleMergeSpec
import BSV2.RAMSampleMergeBill
import BSV2.GenCodeBasis

/-! The geometric extension replaces every abstract parameter of the coding ring and fits the original scan budget up to a factor two. -/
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

def aux (z : WideJob p d b) (v : Request) := Curve.rank p d (samples z v)

theorem curve_fee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    seriesFee F h z (v.expand (aux z v)) ≤
      samples z v*(z.val.cold h+1) +
        2*(v.groups*scanWork (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
          (scores z v) (ell z.val.n) v.width p) := by
  rw [series_sum]
  change _ + (aux z v*v.groups)*sumScan F z v ≤
    _ + 2*(v.groups*(extDegree p (samples z v)*sumScan F z v))
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*extDegree p (samples z v)*v.groups)*sumScan F z v :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Curve.rank_le ..))
    _ = _ := by ring

theorem curve_spec {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false) :
    ∃ J : ↥(targets z v β a) → Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      (∀ o, Function.Injective (J o)) ∧
      ∀ (D : Fin (need (ell z.val.n) β v.width) → Lot z v) (i : Fin v.groups)
        (l : Fin z.val.lanes) o t,
        let B := Curve.basis p d (samples z v)
        let e := Curve.point p d (samples z v)
        Coding.recovery B (Curve.rank_pos p d _) e (targets z v β a) J
          (extract (separate (answers z (v.expand (aux z v)) (merge (coded B e D)))) i l) (o,t) =
          (action z v).mulVec (Slice.lane (D t) i l) o.val :=
  recover_merged (Curve.basis p d _) ha hw hf (Curve.rank_pos ..) (Curve.distinct p d _)

end WideJob
end

end BSV2.RAM.Main.Job
