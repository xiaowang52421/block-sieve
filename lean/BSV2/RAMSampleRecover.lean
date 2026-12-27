import BSV2.RAMSampleCodes
import BSV2.RAMSampleAssigned

/-! Exact values recovered from the actual series responses. This identity does not charge either coding or interpolation to the scan. -/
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
variable {A : Type} [CommRing A] [Algebra (ZMod (p^(d+1))) A]
  {k r : ℕ} (B : PowerVec (ZMod (p^(d+1))) A r)

theorem recover_answers {a β : ℕ} (ha : 1 ≤ a) (hw : v.width=2^a) (hf : v.adj=false)
    (hr : 0 < r) {e : Fin (samples z v) → A} (he : Coding.Separated e) :
    ∃ J : ↥(targets z v β a) → Fin (need (ell z.val.n) β v.width) → Fin (samples z v),
      (∀ o, Function.Injective (J o)) ∧
      ∀ (D : Fin (need (ell z.val.n) β v.width) → Lot z v) (i : Fin v.groups)
        (l : Fin z.val.lanes) o t,
        Coding.recovery B hr e (targets z v β a) J
          (extract (fun u => answers z v (coded B e D u)) i l) (o,t) =
          (action z v).mulVec (Slice.lane (D t) i l) o.val := by
  choose J hinj hit using fun o : ↥(targets z v β a) => samples_distinct ha hw o
  refine ⟨J,hinj,fun D i l o t => ?_⟩
  rw [coded_answers B hf]
  exact Coding.recovery_spec B hr he (action z v) (fun j => selectedSites z v j.val)
    (targets z v β a) J hinj hit (coefficients D i l) (o,t)

end WideJob
end

end BSV2.RAM.Main.Job
