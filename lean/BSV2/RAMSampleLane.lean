import BSV2.RAMSampleSum
import BSV2.AppendixScaleFactorySliceAdjoint

/-! The single program output on each packed lane agrees with projection after the linear map, or its adjoint. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request}

def action (z : WideJob p d b) (v : Request) :=
  oriented v.rev ((ambient z).expandMatrix (Tensor.product (sectionMatrix z v)))

def selectedSites (z : WideJob p d b) (v : Request) (j : ℕ) :=
  Coding.strip (rankAt z) (SparseCount.hits (scores z v) (chunk (axes z) v.width j) (ell z.val.n))

theorem samples_forward (hv : v.adj=false) (Y : Series z v) (j : Fin (samples z v))
    (i : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (answers z v Y j) i l =
      Row.pick (selectedSites z v j.val) ((action z v).mulVec (Slice.lane (Y j) i l)) := by
  change Slice.lane (Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (Y j)) i l = _
  rw [hv]
  exact Slice.forward ..

theorem samples_adjoint (hv : v.adj=true) (Y : Series z v) (j : Fin (samples z v))
    (i : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (answers z v Y j) i l =
      (action z v).transpose.mulVec (Row.pick (selectedSites z v j.val) (Slice.lane (Y j) i l)) := by
  change Slice.lane (Slice.result (ambient z) (sectionMatrix z v) (scores z v)
    (chunk (axes z) v.width j.val) (ell z.val.n) v.adj v.rev (Y j)) i l = _
  rw [hv]
  exact Slice.adjoint ..

end WideJob
end

end BSV2.RAM.Main.Job
