import BSV2.RAMSampleRecover

/-! Place all auxiliary coordinates in the group index. This avoids rebuilding the tables once per coordinate. -/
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
variable {r : ℕ}

def Request.expand (v : Request) (r : ℕ) := {v with groups:=r*v.groups}

def merge (Y : Fin r → Series z v) : Series z (v.expand r) :=
  fun j i => Y (finProdFinEquiv.symm i).1 j (finProdFinEquiv.symm i).2

def separate (Y : Series z (v.expand r)) (u : Fin r) : Series z v :=
  fun j i => Y j (finProdFinEquiv (u,i))

omit [Fact (1<p^(d+1))] in
theorem separate_merge (Y : Fin r → Series z v) : separate (merge Y) = Y := by
  funext u j i
  simp only [separate,merge,Equiv.symm_apply_apply]

theorem answers_merge (Y : Fin r → Series z v) :
    answers z (v.expand r) (merge Y) = merge (fun u => answers z v (Y u)) := by
  funext j i
  change Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (merge Y j) i =
    Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev
      (Y (finProdFinEquiv.symm i).1 j) (finProdFinEquiv.symm i).2
  unfold Slice.result
  split <;> rfl

end WideJob
end

end BSV2.RAM.Main.Job
