import BSV2.RAMSheetSource
import BSV2.RAMDotTranspose

/-! The two memory layouts and their common forward and adjoint table operations. -/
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
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}

abbrev StripeData (z : WideJob p d b) (v : Request) (J : ℕ) :=
  RAM.Rows (p^(d+1)) z.val.lanes (J*v.groups) (points z) (rankAt z)

def cells (z : WideJob p d b) (v : Request) (J : ℕ) :=
  J*v.groups*(points z*rankAt z)

def mixedFee (z : WideJob p d b) (v : Request) (β i K R : ℕ) :=
  Mixer.fee (points z) K R v.groups (rankAt z) (enabled z v β i).card

abbrev columns (z : WideJob p d b) (v : Request) := samples z v * aux z v

namespace AtScale

def release (e : AtScale z v β i) (D : StripeData z v (columns z v)) :
    StripeData z v (blockCount z v β) :=
  Mixer.mix (enabled z v β i) e.coefficientsAt D

def injectRows (e : AtScale z v β i) (D : StripeData z v (blockCount z v β)) :
    StripeData z v (columns z v) :=
  Mixer.mix (enabled z v β i) (fun j r k => e.coefficientsAt j k r) D

end AtScale

omit [Fact (1<p^(d+1))] in
theorem cells_mul (z : WideJob p d b) (v : Request) (J : ℕ) :
    cells z v J = J * volume z v := Nat.mul_assoc ..

end WideJob
end

end BSV2.RAM.Main.Job
