import BSV2.RAMSampleChosen

/-! End-to-end decoding identity for the specific ring, geometric points and the first k hits in canonical order. -/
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
open Gen.Slots
variable {a β : ℕ}

def blockCount (z : WideJob p d b) (v : Request) (β : ℕ) :=
  SparseCount.need (ell z.val.n) β v.width

def packets (D : Fin (blockCount z v β) → Lot z v) : Series z (v.expand (aux z v)) :=
  merge (coded (Curve.basis p d _) (Curve.point p d _) D)

def decoded (ha : 1≤a) (hw : v.width=2^a) (Y : Series z (v.expand (aux z v)))
    (i : Fin v.groups) (l : Fin z.val.lanes) (o : ↥(targets z v β a))
    (t : Fin (blockCount z v β)) :=
  Coding.recovery (Curve.basis p d _) (Curve.rank_pos p d _) (Curve.point p d _)
    (targets z v β a) (firstSlots ha hw) (extract (separate Y) i l) (o,t)

theorem chosen_correct (ha : 1≤a) (hw : v.width=2^a) (hf : v.adj=false)
    (D : Fin (blockCount z v β) → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (o : ↥(targets z v β a)) (t : Fin (blockCount z v β)) :
    decoded ha hw (answers z (v.expand (aux z v)) (packets D)) i l o t =
      (action z v).mulVec (Slice.lane (D t) i l) o.val := by
  unfold decoded packets aux
  rw [answers_merge]
  erw [separate_merge (z:=z) (v:=v),coded_answers (z:=z) (v:=v) _ hf]
  exact Coding.recovery_spec (Curve.basis p d _) (Curve.rank_pos p d _)
    (Curve.distinct p d _) (action z v) (fun j => selectedSites z v j.val)
    (targets z v β a) (firstSlots ha hw) (fun r => (coverage ha hw r).injective)
    (firstSlots_hits ha hw) (coefficients D i l) (o,t)

end WideJob
end

end BSV2.RAM.Main.Job
