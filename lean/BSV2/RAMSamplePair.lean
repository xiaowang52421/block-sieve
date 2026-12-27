import BSV2.RAMSampleLane

/-! Transpose the entire ordered stack, pairing matching slots without interchanging sample indices. -/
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

theorem samples_pair (X Y : Series z v) (i : Fin v.groups) (l : Fin z.val.lanes) :
    ∑ j, BSV2.pairing (Slice.lane (answers z {v with adj:=true} X j) i l) (Slice.lane (Y j) i l) =
    ∑ j, BSV2.pairing (Slice.lane (X j) i l) (Slice.lane (answers z {v with adj:=false} Y j) i l) := by
  refine sum_congr rfl fun j _ => ?_
  exact Slice.dual (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.rev (X j) (Y j) i l

end WideJob
end

end BSV2.RAM.Main.Job
