import BSV2.RAMSampleLane
import BSV2.Assigned

/-! Coordinate order for the auxiliary extension. One series for each basis coordinate represents k original batches. -/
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

abbrev Site (z : WideJob p d b) := Coding.Cell ((engine p d b).grid z) (rankAt z)

def coefficients (D : Fin k → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (x : Fin k × Site z) := D x.1 i x.2 l

def coded (e : Fin (samples z v) → A) (D : Fin k → Lot z v) (u : Fin r) : Series z v :=
  fun j i x l => Coding.sampleCode B e (fun t => D t i x l) (j,u)

def extract (Y : Fin r → Series z v) (i : Fin v.groups) (l : Fin z.val.lanes)
    (x : Coding.Scans (samples z v) r (Site z)) := Y x.2.1 x.1 i x.2.2 l

theorem coded_answers (hf : v.adj=false) (e : Fin (samples z v) → A)
    (D : Fin k → Lot z v) (i : Fin v.groups) (l : Fin z.val.lanes) :
    extract (fun u => answers z v (coded B e D u)) i l =
      Coding.scanAll (action z v) (fun j => selectedSites z v j.val)
        (Coding.encodeAll B e (coefficients D i l)) := by
  funext x
  change Slice.lane (answers z v (coded B e D x.2.1) x.1) i l x.2.2 = _
  rw [samples_forward hf]
  rfl

end WideJob
end

end BSV2.RAM.Main.Job
